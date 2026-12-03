-- Prove2me | solution 1 for Formalism.L2.Col.heckeFam_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:33:24.091928+00:00
-- url     : https://prove2.me/submissions/c7d67ee1-b541-48a0-9c9f-d61639682180

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_0d.hex_38.Thm_Formalism_L2_Col_DecoPts_card_nb
import Theorems.hex_91.hex_93.Thm_Formalism_L2_Col_gaussBin_eq_zero
import Theorems.hex_b0.hex_d2.Thm_Formalism_L2_Col_heckeD_op_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E)))
    (P : LevOff ST SG S0) {i : ℕ} (hi : n < i) : heckeFam c S0 (P, i) = 0 := by
  refine LinearMap.ext fun φ => Subtype.ext (funext fun d => ?_)
  have h : c.nb P.1.asIdeal i d = ∅ := by
    rw [← Finset.card_eq_zero, c.card_nb P i d, gaussBin_eq_zero _ hi]
  change (((heckeD c P.1.asIdeal i).op φ : S.EqFun) : S.D → S.V) d = _
  rw [heckeD_op_apply, h, Finset.sum_empty]
  rfl
end Formalism.L2.Col
