-- Prove2me | solution 1 for GlobalTheory.BotMatch.mem_localLattice_iff_forall_addChar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:54.556472+00:00
-- url     : https://prove2.me/submissions/4309223a-d218-441e-888b-fbb83e899b83

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzEqPureTensorOfFiniteSlicesStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_d1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerFixedFunctionsProportionalOfSelfDualStatement
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemScLatOfMem
import Definitions.hex_e9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPtLeClosureAndSelfDual
import Definitions.hex_45.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewGramInrInl
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Theorems.hex_1c.hex_42.Thm_GlobalTheory_BotMatch_m_smul
import Theorems.hex_a5.hex_e6.Thm_GlobalTheory_BotMatch_cut_mem
import Theorems.hex_09.hex_ed.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_cut_mem
import Theorems.hex_f0.hex_a1.Thm_GlobalTheory_AdelicCoord_infPart_smul
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_BigDatLat_infPart_smul
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_BigDatLat_smul_eq_of_at
import Theorems.hex_5c.hex_fc.Thm_GlobalTheory_BigDatLat_symplO_swap
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LatVac_mem_of_char
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
variable {D : D7} {S T : HSp D} {n k : ℕ} (m : Matrix (Fin n) (Fin k) (AE D) ≃ₗ[AE D] WO S T) (Λ : AddSubgroup (WO S T))
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.BotMatch
theorem _root_.solution (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    (B : Matrix (Fin n) (Fin k) (AE D) → Matrix (Fin n) (Fin k) (AE D) → AF D.host.F)
    (hB : ∀ x y, B x y = symplO S T (m x) (m y)) (v : Pl D.host.F) (z : Matrix (Fin n) (Fin k) (AE D))
    (hz : At (evFin D.host.F v) z) : z ∈ lattice₂ m (latA ΛS ΛT) v ↔ ∀ γ ∈ lattice₂ m (latA ΛS ΛT) v, ψ (B z γ) = 1 := by
  constructor
  · intro h γ hγ
    rw [hB, GlobalTheory.LatVac.char_sympl_eq_one hψ hS hT h.2 hγ.2]
  · intro h
    have hz' : liftV v (1 : Fv D.host.F v) • m z = m z := by rw [← m_smul, GlobalTheory.BigDatLat.smul_eq_of_at hz]
    refine ⟨hz, GlobalTheory.LatVac.mem_of_char hψ hS hT ?_ fun x hx => ?_⟩
    · rw [← hz']
      exact Matrix.ext fun _ _ => GlobalTheory.BigDatLat.infPart_smul v _
    · have := h _ (cut_mem m v hx)
      rwa [hB, m_smul, m.apply_symm_apply, GlobalTheory.BigDatLat.symplO_swap, hz'] at this
end GlobalTheory.BotMatch
