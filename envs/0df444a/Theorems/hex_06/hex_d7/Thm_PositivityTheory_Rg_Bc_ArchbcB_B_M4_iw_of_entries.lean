-- Prove2me | Theorems.hex_06.hex_d7.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iw_of_entries
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.iw_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:00.041825+00:00
-- url     : https://prove2.me/theorems/06d7e2a4-e6fc-57cb-b146-630416daa627
-- title:
--   M4: iw of entries
-- statement:
--   The M4 construction uses the iw of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/IwFacts.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/IwFacts.lean#L36-L56

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_mem_tor_of_offDiag
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nlo_of
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nup_of
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_contract
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_value_subset
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_levi_comm
import Theorems.hex_81.hex_97.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_lo_entries
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_ratio_lt_one
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_sub_one_le
import Theorems.hex_19.hex_4b.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_torEmb_diag
import Theorems.hex_cd.hex_d4.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_up_entries
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_inv_diag
import Theorems.hex_82.hex_be.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_diag_ne_zero_of_offDiag
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nlo_entries
import Theorems.hex_d1.hex_d3.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nup_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
open GlobalTheory.CompanionTheory.LbElem.JPredDom (torEmb_diag up_entries lo_entries ratio_lt_one exists_contract exists_value_subset
  sub_one_le levi_comm val_inv_diag)
open GlobalTheory.CompanionTheory.LbElem.MonomialInJ (nup_entries nlo_entries diag_ne_zero_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (tor_offDiag mem_tor_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.IwahoriLDU (mem_Nup_of mem_Nlo_of)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.iw_of_entries {n : ℕ} (g : GL (Fin n) k) (h1 : ∀ i j, valuation k ((g : Matrix (Fin n) (Fin n) k) i j) ≤ 1)
    (h2 : ∀ i j, valuation k (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤ 1)
    (h3 : ∀ i j, j < i → valuation k ((g : Matrix (Fin n) (Fin n) k) i j) < 1) : g ∈ iwahori k (Fin n) := by sorry
