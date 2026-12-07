-- Prove2me | Theorems.hex_14.hex_95.Thm_GlobalTheory_AdelicLimit_tendsto_finAdele
-- name    : GlobalTheory.AdelicLimit.tendsto_finAdele
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:00:55.46479+00:00
-- url     : https://prove2.me/theorems/1495d2f3-3df1-5af6-9007-89558134a179
-- title:
--   Adelic Limit: tendsto fin Adele
-- statement:
--   The Adelic Limit construction uses the tendsto fin Adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L34-L60

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicLimit
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdelicLimit.tendsto_finAdele (f : Finset (HeightOneSpectrum (𝓞 F)) → FiniteAdeleRing (𝓞 F) F)
    (y g : FiniteAdeleRing (𝓞 F) F) (hin : ∀ T, ∀ v ∈ T, f T v = y v) (hout : ∀ T, ∀ v, v ∉ T → f T v = g v) :
    Tendsto f atTop (𝓝 y) := by sorry
