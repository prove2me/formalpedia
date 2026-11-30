-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgGu.PsiGP.psiMinus_cInd_equiv_smInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:29:58.69122+00:00
-- url     : https://prove2.me/submissions/35cd94f0-07ba-45df-84d1-46c3cce318c2

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoFunSmooth
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuousStatement
import Definitions.hex_68.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosedStatement
import Definitions.hex_07.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolicStatement
import Definitions.hex_a0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormulaStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentStatement
import Definitions.hex_a7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjectiveStatement
import Definitions.hex_9e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernelStatement
import Definitions.hex_1a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiGpCommutationHolds
import Theorems.hex_8e.hex_cb.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_coinv_intertwine
import Theorems.hex_92.hex_80.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_exE
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu GlobalTheory.CompanionTheory.RgGu.PsiGP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m j : ℕ} (ρ : GRep k m) (τ : MRep k j)
namespace GlobalTheory.CompanionTheory.RgGu.PsiGP
theorem _root_.solution (hρ : IsSmooth ρ.ρ) (hτ : IsSmooth τ.ρ) :
    Nonempty ((twist (psiMinus k (cInd (MirabolicParabolic k m j) (sig ρ τ))) (dpow (m + j) (-1 / 2))).Equiv
      (smInd (parab k (eMJ m j)) (sigP ρ τ))) := by
  refine (exE ρ τ hρ hτ).elim fun E hE => ?_
  have key := coinv_intertwine _ _ _ (levi k (m + j)) (dpow (m + j) (-1 / 2)) _ _ _ E hE
  refine ⟨Representation.Equiv.mk E ?_⟩
  intro g
  refine LinearMap.ext fun y => ?_
  refine Submodule.Quotient.induction_on _ y fun f => ?_
  have h1 : twist (psiMinus k (cInd (MirabolicParabolic k m j) (sig ρ τ))) (dpow (m + j) (-1 / 2)) g (Submodule.Quotient.mk f) =
      ((dpow (m + j) (-1 / 2) g : ℂˣ) : ℂ) • Submodule.Quotient.mk (cInd (MirabolicParabolic k m j) (sig ρ τ) (levi k (m + j) g) f) := rfl
  have h2 : E (twist (psiMinus k (cInd (MirabolicParabolic k m j) (sig ρ τ))) (dpow (m + j) (-1 / 2)) g (Submodule.Quotient.mk f)) =
      smInd (parab k (eMJ m j)) (sigP ρ τ) g (E (Submodule.Quotient.mk f)) := (congrArg E h1).trans (key g f)
  exact h2
end GlobalTheory.CompanionTheory.RgGu.PsiGP
