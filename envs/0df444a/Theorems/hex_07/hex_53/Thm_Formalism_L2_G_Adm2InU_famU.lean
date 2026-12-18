-- Prove2me | Theorems.hex_07.hex_53.Thm_Formalism_L2_G_Adm2InU_famU
-- name    : Formalism.L2.G.Adm2InU.famU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:32:45.420832+00:00
-- url     : https://prove2.me/theorems/0753aa7c-6081-5e67-b8ff-1ff542fb7f46
-- title:
--   Adm2 In U: fam U
-- statement:
--   The Adm2 In U construction uses the fam U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L263-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L263-L300

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.G.Adm2InU.famU {eps : ℝ} (he : 0 < eps) (Fm : FamP eps)
    (g1 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), ∀ u, product_first_zeroth_parts.Conclusion6 (Fm.D x i) u)
    (g2 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), TwistedPointIntegral (Fm.D x i) (Fm.ex x hx i).tw)
    (g3 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), PeriodClassSumWeyl (Fm.D x i))
    (g4 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), TwistedPeriodAdmissible (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw)
    (hS : WeilJacquetShalikaLaw.ServF Fm)
    (ha : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      ∀ u, product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u ∧ TwistedColumnBoundAtT (Fm.X x i) (Fm.ex x hx i).tw u)
    (hb : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), LevelPrimeCoprimeStabiliser (Fm.D x i))
    {C1 : ℝ} (hCL : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, UsedTuplesBoundByConstant (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1)
    (hSg : familySizeBoundAtTypePrime Fm C1) :
    (∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i)) ∧
      (∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.adm12 (Fm.D x i) (Fm.L x i)) := by sorry
