-- Prove2me | Theorems.hex_3e.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_0878ea7690e6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_0878ea7690e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:33.840414+00:00
-- url     : https://prove2.me/theorems/3e975d5d-57d6-55a7-a616-30e969761c4f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore comp Hom ad Mat 0878ea7690e6: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore comp Hom ad Mat 0878ea7690e6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore comp Hom ad Mat 0878ea7690e6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore comp Hom ad Mat 0878ea7690e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryElementPrescribedBlocks.lean#L40-L49

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_6f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocks
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_0878ea7690e6 {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (hθ : IsInfFam θ) (Y : Matrix (Fin a) (Fin b) D.host.E) :
    (adMat D.host.F Y).map (compHom θ τ) = Y.map (tauE D τ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«compHom_adMat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_compHom_adMat_0878ea7690e6
