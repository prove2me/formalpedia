-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.GluingInclusion.wexp_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:04:07.048663+00:00
-- url     : https://prove2.me/submissions/83508c82-6717-4245-aa4d-e7c4774ccdfe

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_14.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AdmissibleTransport
import Theorems.hex_3a.hex_12.Thm_PositivityTheory_Rg_BcB_F_Eig_GluingInclusion_cone_anti
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
theorem _root_.solution (n : ℕ) {l : Fin (n / 2) → ℤ} (hl : Cone l) {i j : Fin n} (h : i < j) :
    wexp n l j < wexp n l i := by
  have hij : (i : ℕ) < j := h
  have hjn := j.2
  unfold wexp
  by_cases hj : (j : ℕ) < n / 2
  · rw [dif_pos hj, dif_pos (show (i : ℕ) < n / 2 by omega)]
    exact cone_anti hl (Fin.mk_lt_mk.2 hij)
  · rw [dif_neg hj]
    by_cases hi : (i : ℕ) < n / 2
    · rw [dif_pos hi]
      have := hl.2 ⟨i, hi⟩
      split_ifs with hj'
      · have := hl.2 ⟨_, hj'⟩
        omega
      · omega
    · rw [dif_neg hi]
      by_cases hj' : n - 1 - (j : ℕ) < n / 2
      · rw [dif_pos hj']
        by_cases hi' : n - 1 - (i : ℕ) < n / 2
        · rw [dif_pos hi']
          have := cone_anti hl (Fin.mk_lt_mk.2 (show n - 1 - (j : ℕ) < n - 1 - i by omega) :
            (⟨n - 1 - (j : ℕ), hj'⟩ : Fin (n / 2)) < ⟨n - 1 - (i : ℕ), hi'⟩)
          omega
        · rw [dif_neg hi']
          have := hl.2 ⟨_, hj'⟩
          omega
      · exfalso
        omega
end PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
