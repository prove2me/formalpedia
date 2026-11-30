-- Prove2me | Theorems.hex_3f.hex_8c.Thm_PositivityTheory_PfBern_Unit_traceD_equiv
-- name    : PositivityTheory.PfBern.Unit.traceD_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:40.101215+00:00
-- url     : https://prove2.me/theorems/3f8c1041-0785-571d-bb73-78b4d44fa38e
-- title:
--   Unit: trace D equiv
-- statement:
--   The Unit construction uses the trace D equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/HasTraceDistrOfAdmissible.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/HasTraceDistrOfAdmissible.lean#L54-L75

import Mathlib
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Definitions.hex_95.hex_8f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_LevelSmulSmul
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.PfBern.Unit.traceD_equiv (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ρ : Representation ℂ G V}
    (hρ : IsAdmissible ρ) (Pr : (G → ℂ) →ₗ[ℂ] testFn G) (hPr : ∀ f : testFn G, Pr f = f) (g : G)
    (S : Module.End ℂ V) (f : G → ℂ) (hf : f ∈ testFn G) :
    traceD μ hρ Pr (ρ g⁻¹ * S * ρ g) f = traceD μ hρ Pr S (conjFn g f) := by sorry
