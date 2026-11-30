-- Prove2me | Theorems.hex_45.hex_75.Thm_GlobalTheory_Grow_evalV_repr
-- name    : GlobalTheory.Grow.evalV_repr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:54.066676+00:00
-- url     : https://prove2.me/theorems/45750c92-a796-541f-94eb-06e1d674bf65
-- title:
--   Grow: eval V repr
-- statement:
--   The Grow construction uses the eval V repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L63-L70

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

theorem GlobalTheory.Grow.evalV_repr (v : HeightOneSpectrum (𝓞 F)) (z : AF F ⊗[F] E) (k : ι) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v ((Algebra.TensorProduct.basis (Af F) b).repr
      (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E) z) k) =
      (Algebra.TensorProduct.basis (Fv F v) b).repr (compFin F E v z) k := by sorry
