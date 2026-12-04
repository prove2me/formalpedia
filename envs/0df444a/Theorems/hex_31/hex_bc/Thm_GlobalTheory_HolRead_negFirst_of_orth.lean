-- Prove2me | Theorems.hex_31.hex_bc.Thm_GlobalTheory_HolRead_negFirst_of_orth
-- name    : GlobalTheory.HolRead.negFirst_of_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:03.087724+00:00
-- url     : https://prove2.me/theorems/31bcbd02-fb09-5dfc-8442-41b23542cd45
-- title:
--   Hol Read: neg First of orth
-- statement:
--   The Hol Read construction uses the neg First of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDictionaryExistsGoodEmbedding.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseDictionaryExistsGoodEmbedding.lean#L48-L71

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
variable {D : D7}

theorem GlobalTheory.HolRead.negFirst_of_orth (V : HSp D) (X : Data D.host.E V.rank) (hW : ModelW V rfl X)
    (hΨ : ∀ ρ, tauE D ρ ∈ X.Ψ) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hO : IsOrthogonalFrame X x₀) :
    NegFirst V X.p0 fun ρ => x₀ (tauE D ρ) := by sorry
