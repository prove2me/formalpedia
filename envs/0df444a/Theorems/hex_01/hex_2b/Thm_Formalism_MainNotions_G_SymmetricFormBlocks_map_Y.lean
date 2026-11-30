-- Prove2me | Theorems.hex_01.hex_2b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_map_Y
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.map_Y
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:52:47.232654+00:00
-- url     : https://prove2.me/theorems/012bcaa3-5399-551c-85c1-135f930ac081
-- title:
--   Symmetric Form Blocks: map Y
-- statement:
--   The Symmetric Form Blocks construction uses the map Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L73-L79

import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (ι : ℚ_[p] →+* KK O)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.map_Y {N r : ℕ} [NeZero r] (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    (y : MvPolynomial (Fin N × Fin r) ℚ_[p]) (hy : y ∈ Formalism.GM.M.Y p (r := r) (gmL LL) J M) :
    map ι y ∈ Yjt (KK O) (r := r) LL J M := by sorry
