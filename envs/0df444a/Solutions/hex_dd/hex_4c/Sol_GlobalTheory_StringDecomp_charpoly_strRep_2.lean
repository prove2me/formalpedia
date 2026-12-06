-- Prove2me | solution 2 for GlobalTheory.StringDecomp.charpoly_strRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:45.276677+00:00
-- url     : https://prove2.me/submissions/a246799a-876a-4bbb-a0c5-fc476e347d65

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_StringDecomp_charpoly_smul
import Theorems.hex_01.hex_88.Thm_P2M_GlobalTheory_StringDecomp_twGL_val__ae98591641f9
import Theorems.hex_91.hex_02.Thm_P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
import Theorems.hex_78.hex_92.Thm_P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.StringDecomp
theorem _root_.solution [CharZero K] {a : ℕ} (ρ : Γ →* GL (Fin a) K) (e : Γ →* Kˣ) (g : Γ) : ∀ d : ℕ,
    ((strRep ρ e d g : GL _ K) : Matrix (Fin (a * d)) (Fin (a * d)) K).charpoly =
      ∏ j ∈ Finset.range d, ((ρ g : GL _ K) : Matrix (Fin a) (Fin a) K).charpoly.scaleRoots ((e g : K) ^ j)
  | 0 => by rw [Finset.prod_range_zero]; exact charpoly_zero' (Nat.mul_zero a) _
  | d + 1 => by
    show ((sumRep (strRep ρ e d) (twGL ρ (e ^ d)) g : GL _ K) :
      Matrix (Fin (a * d + a)) (Fin (a * d + a)) K).charpoly = _
    rw [charpoly_sumRep', solution ρ e g d, Finset.prod_range_succ, twGL_val',
      charpoly_smul _ (Units.ne_zero _), MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
end GlobalTheory.StringDecomp
