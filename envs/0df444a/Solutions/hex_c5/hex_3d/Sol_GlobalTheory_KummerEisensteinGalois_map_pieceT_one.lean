-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.map_pieceT_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:09:42.053164+00:00
-- url     : https://prove2.me/submissions/0a321bc1-0f48-49a0-9330-5f4535d5d873

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_d1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MapOneDirichlet
import Theorems.hex_7b.hex_39.Thm_GlobalTheory_KummerEisensteinGalois_map_smF_hom
import Theorems.hex_ff.hex_c9.Thm_GlobalTheory_KummerEisensteinGalois_map_cmul_hom
import Theorems.hex_df.hex_92.Thm_GlobalTheory_KummerEisensteinGalois_map_one_dirichlet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution : ∀ (N p m k : ℕ) [NeZero p] (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (c d : ℤ) (w w' : ℤ × ℤ)
    (ζ : K) (S : Finset (GL (Fin 2) (ZMod (p ^ m)))) (r : ℕ),
    f (pieceT N p m m k (1 : DirichletCharacter K (p ^ m)) c d w w' ζ S r) =
      pieceT N p m m k (1 : DirichletCharacter L (p ^ m)) c d w w' (f ζ) S r := by
  intro N p m k _ K L _ _ _ _ f c d w w' ζ S r
  simp only [pieceT, map_mul, map_neg, map_zpow₀, map_natCast, map_sum, map_cmul_hom, map_smF_hom, map_one_dirichlet]
end GlobalTheory.KummerEisensteinGalois
