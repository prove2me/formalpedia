-- Prove2me | Theorems.hex_21.hex_57.Thm_GlobalTheory_Grow_coord_le_absFin
-- name    : GlobalTheory.Grow.coord_le_absFin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:37.886842+00:00
-- url     : https://prove2.me/theorems/2157f82b-7041-5798-914d-9e4864e3dbca
-- title:
--   Grow: coord le abs Fin
-- statement:
--   The Grow construction uses the coord le abs Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L36-L52

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {ι : Type} [Fintype ι]
  (b : Module.Basis ι F E)

theorem GlobalTheory.Grow.coord_le_absFin {b' : ι → E} (hb : ∀ x k, Algebra.trace F E (b' k * x) = b.repr x k)
    (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v ⊗[F] E) (k : ι) :
    ‖(Algebra.TensorProduct.basis (Fv F v) b).repr y k‖₊ ≤ absFin F v ((1 : Fv F v) ⊗ₜ[F] b' k) * absFin F v y := by sorry
