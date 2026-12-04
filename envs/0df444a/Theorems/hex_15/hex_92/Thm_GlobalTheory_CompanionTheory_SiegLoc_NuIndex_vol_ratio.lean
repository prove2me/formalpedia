-- Prove2me | Theorems.hex_15.hex_92.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_vol_ratio
-- name    : GlobalTheory.CompanionTheory.SiegLoc.NuIndex.vol_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:11:27.00404+00:00
-- url     : https://prove2.me/theorems/1592f24f-7f4b-5f7c-92dc-887bd29e9e1b
-- title:
--   Nu Index: vol ratio
-- statement:
--   The Nu Index construction uses the vol ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L71-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L71-L104

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.NuIndex
open MeasureTheory
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.CompanionTheory.SiegLoc.NuIndex.vol_ratio (lam : Measure V) [lam.IsAddHaarMeasure] (L : AddSubgroup V) (hLo : IsOpen (L : Set V))
    (hLc : IsCompact (L : Set V)) (φ : V →+ V) (hφ : Continuous φ) {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (f : P →+ V) (g : P →+ Q) (hr : f.range = L.map φ) (hfg : ∀ p, g p = 0 ↔ f p ∈ L) :
    (lam {x | ∃ y ∈ L, ∃ y' ∈ L, x = y + φ y'} / lam L).toReal = Nat.card (Set.range g) := by sorry
