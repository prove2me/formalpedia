-- Prove2me | Theorems.hex_41.hex_b3.Thm_GlobalTheory_VWeil_IrrW_mono0
-- name    : GlobalTheory.VWeil.IrrW.mono0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:27:26.029483+00:00
-- url     : https://prove2.me/theorems/41b34caa-c02f-56c2-8c0d-4c4f2072230c
-- title:
--   Irr W: mono0
-- statement:
--   The Irr W construction uses the mono0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/SumTrWEqZeroOfFrobCoset.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/SumTrWEqZeroOfFrobCoset.lean#L201-L203

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
import Definitions.hex_8d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilGroupIsSemisimpleOfSemisimpleFrob
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSemisimple
import Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SumTrWEqZeroOfFrobCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.VWeil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.VWeil.IrrW.mono0 (z : IrrW h) : z.1.mono0 := by sorry
