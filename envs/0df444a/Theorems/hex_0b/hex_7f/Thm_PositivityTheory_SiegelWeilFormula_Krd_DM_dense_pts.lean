-- Prove2me | Theorems.hex_0b.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_dense_pts
-- name    : PositivityTheory.SiegelWeilFormula.Krd.DM.dense_pts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:13:29.906395+00:00
-- url     : https://prove2.me/theorems/0b7f5bc5-854b-51dc-b627-88dd36fc07bc
-- title:
--   DM: dense pts
-- statement:
--   The DM construction uses the dense pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/OrthogonalFormMulTranspose.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/OrthogonalFormMulTranspose.lean#L126-L131

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Krd.DM.dense_pts (h : IsCMExt F E σ) (τ : E →+* ℂ) (ε : ℤˣ) {V : Set (M2 n)} (hV : IsOpen V) {h0 : M2 n}
    (h0V : h0 ∈ V) (h0U : InU (Qc n ε)ᵀ h0) :
    ∃ X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E, X.map τ ∈ V ∧ InU (Qc n ε)ᵀ (X.map τ) := by sorry
