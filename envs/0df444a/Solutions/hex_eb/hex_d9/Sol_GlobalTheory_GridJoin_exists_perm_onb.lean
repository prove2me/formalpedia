-- Prove2me | solution 1 for GlobalTheory.GridJoin.exists_perm_onb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:45.399743+00:00
-- url     : https://prove2.me/submissions/a39556de-39a5-4623-aa01-2e5e20955acf

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Definitions.hex_16.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormulaStatement
import Definitions.hex_be.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCountStatement
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardWeightSetGridEqGridRowSpaceRankStatement
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Theorems.hex_80.hex_a1.Thm_GlobalTheory_GridJoin_jm_submatrix
import Theorems.hex_20.hex_4d.Thm_GlobalTheory_GridJoin_gram_submatrix
import Theorems.hex_17.hex_be.Thm_GlobalTheory_GridJoin_mul_submatrix_cols
import Theorems.hex_36.hex_88.Thm_GlobalTheory_GridJoin_submatrix_mul_jm
import Theorems.hex_2c.hex_62.Thm_GlobalTheory_GridJoin_card_false_of_gram
import Theorems.hex_2c.hex_47.Thm_GlobalTheory_GridJoin_exists_perm_of_card_false
import Theorems.hex_50.hex_21.Thm_GlobalTheory_GridJoin_exists_isEnum_of_regular
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.SignedHC
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
namespace GlobalTheory.GridJoin
theorem _root_.solution {D : D7} {V : HSp D} (hV : V.SigOK) (τ : D.what₂.Tau) {S : SPar}
    (hS : SignedHC.IsRegular S) (hc : S.card = V.rank) (hm : SignedHC.nMinus S = (V.sig (tauE D τ)).2)
    {O C : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (h : ∃ ε : Fin V.rank → Bool, Oᴴ * gramAt D V τ * O = Formalism.REAL.Jm ε ∧ C * O = O * Formalism.REAL.Jm ε) :
    ∃ σ : Equiv.Perm (Fin V.rank), ∃ (lam : Fin V.rank → ℝ) (ε : Fin V.rank → Bool), IsEnum S lam ε ∧
      (O.submatrix id σ)ᴴ * gramAt D V τ * O.submatrix id σ = Formalism.REAL.Jm ε ∧
      C * O.submatrix id σ = O.submatrix id σ * Formalism.REAL.Jm ε := by
  obtain ⟨ε, h1, h2⟩ := h
  obtain ⟨lam, ε', hE, hc'⟩ := exists_isEnum_of_regular hS hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_false ε ε' (by rw [card_false_of_gram hV τ h1, hc', hm])
  have e : ε ∘ σ = ε' := funext hσ
  refine ⟨σ, lam, ε', hE, ?_, ?_⟩
  · rw [gram_submatrix, h1, jm_submatrix, e]
  · rw [mul_submatrix_cols, h2, submatrix_mul_jm, e]
end GlobalTheory.GridJoin
