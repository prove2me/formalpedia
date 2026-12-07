-- Prove2me | solution 1 for GlobalTheory.BlockSum.exists_common_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:03:28.408961+00:00
-- url     : https://prove2.me/submissions/04772736-35e6-4400-bc09-da32b2f427fe

import Mathlib
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasString
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIsTheRun
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockSum
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Pst
open Formalism.MainNotions.N (mapRep)
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O)
  {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {n : ℕ} (e : (Σ j, Fin (a j)) ≃ Fin n)
  {r : ∀ j, ↥Gw →* GL (Fin (a j)) (Om l)}
omit [DecidableEq ι]
namespace GlobalTheory.BlockSum
theorem _root_.solution (h : ∀ j, ∃ L r', IsModel Bw (r j) L r') (L₀ : FinExt l) :
    ∃ L : FinExt l, L₀.1 ≤ L.1 ∧ Bw.LL.1 ≤ L.1 ∧ ∃ r' : ∀ j, ↥Gw →* GL (Fin (a j)) ↥L.1,
      ∀ j, IsModel Bw (r j) L (r' j) := by
  choose L r' hr using h
  have := fun j => (L j).2
  let M : FinExt l := supExt (supExt L₀ Bw.LL)
    ⟨⨆ j, (L j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have hl : ∀ j, (L j).1 ≤ M.1 := fun j => (le_iSup (fun j => (L j).1) j).trans le_sup_right
  exact ⟨M, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, _, fun j => (hr j).enlarge (hl j)⟩
end GlobalTheory.BlockSum
