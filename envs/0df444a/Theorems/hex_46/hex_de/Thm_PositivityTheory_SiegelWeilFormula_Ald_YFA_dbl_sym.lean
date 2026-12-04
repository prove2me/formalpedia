-- Prove2me | Theorems.hex_46.hex_de.Thm_PositivityTheory_SiegelWeilFormula_Ald_YFA_dbl_sym
-- name    : PositivityTheory.SiegelWeilFormula.Ald.YFA.dbl_sym
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:05:21.399993+00:00
-- url     : https://prove2.me/theorems/46de5aa8-d00b-5152-8252-81ec8ba1ba42
-- title:
--   YFA: dbl sym
-- statement:
--   The YFA construction uses the dbl sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SigSig.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SigSig.lean#L36-L38

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Definitions.hex_89.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroConjNegOfCmExtensionStatement
import Definitions.hex_2e.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SigSig
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.YFA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem PositivityTheory.SiegelWeilFormula.Ald.YFA.dbl_sym {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {e₀ : E} (hJ : ∀ i j, σ (J j i) = e₀ * J i j) :
    ((dbl J).map (σ : E →+* E))ᵀ = e₀ • dbl J := by sorry
