-- Prove2me | Theorems.hex_32.hex_4d.Thm_UpperTheory_KN_exists_embedding_and_eigenvectors_of_admissible_decomposition
-- name    : UpperTheory.KN.exists_embedding_and_eigenvectors_of_admissible_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:34:41.70354+00:00
-- url     : https://prove2.me/theorems/324dc235-425d-58e3-9c45-96c75d3dc837
-- title:
--   KN: exists embedding and eigenvectors of admissible decomposition
-- statement:
--   The KN construction uses the exists embedding and eigenvectors of admissible decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsEmbeddingAndEigenvectorsOfAdmissibleDecomp.lean#L101-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsEmbeddingAndEigenvectorsOfAdmissibleDecomp.lean#L101-L124

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_71.hex_06.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsEmbeddingAndEigenvectorsOfAdmissibleDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases UpperTheory.KN

theorem UpperTheory.KN.exists_embedding_and_eigenvectors_of_admissible_decomposition :
    ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
      (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw), TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π →
      (∃ iW : (Fin D.R.r → ↥C.LL.1) →ₗ[↥C.LL.1] (Fin D.R.nV → ↥C.LL.1), Function.Injective iW ∧
        ∀ g v, iW (((locOC C (WpO D.nd i ρ π) g).map (algebraMap ↥(OL C.LL) ↥C.LL.1)).mulVec v) =
          ((locOC C (rTwO D.nd i r π) g).map (algebraMap ↥(OL C.LL) ↥C.LL.1)).mulVec (iW v)) ∧
      ∀ c ∈ Finset.Icc 1 D.R.t, ∃ e : Fin D.R.nV → ↥C.LL.1, e ≠ 0 ∧
        ∀ g, ((locOC C (rTwO D.nd i r π) g).map (algebraMap ↥(OL C.LL) ↥C.LL.1)).mulVec e =
          ((chiOC C (chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (↥(OL C.LL))ˣ) : ↥(OL C.LL)) • e := by sorry
