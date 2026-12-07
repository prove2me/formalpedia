-- Prove2me | Theorems.hex_36.hex_86.Thm_GlobalTheory_SplitVacAnyPrime_doubled_vac_eigen_any
-- name    : GlobalTheory.SplitVacAnyPrime.doubled_vac_eigen_any
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:16:18.425218+00:00
-- url     : https://prove2.me/theorems/3686da08-0d11-55b4-8065-d57a062e10f7
-- title:
--   Split Vac Any Prime: doubled vac eigen any
-- statement:
--   The Split Vac Any Prime construction uses the doubled vac eigen any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertVacuumEigenvalueEqOne.lean#L23-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertVacuumEigenvalueEqOne.lean#L23-L76

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_69.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorSource
import Definitions.hex_7f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceDarbouxWeil
import Definitions.hex_04.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalVacuumFixed
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzTensorNeZeroStatement
import Definitions.hex_ef.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMemStatement
import Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizerStatement
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceIdempotentLatticeStatement
import Definitions.hex_ae.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVectorStatement
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertVacuumEigenvalueEqOne
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_VDblEigAny_doubled_vac_eigen_any
import Theorems.hex_24.hex_8a.Thm_GlobalTheory_VDblEigSplit_doubled_vac_eigen_any

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitVacAnyPrime
open GlobalTheory.DblVacSiegel

theorem GlobalTheory.SplitVacAnyPrime.doubled_vac_eigen_any : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F),
    ∀ (d' : Darboux (symp (cA σ) (-1 : AE F E) (incM F G.W.J) (incM F G.V'.J)) (Fin a' × Fin (a + a'))),
    (∀ x : Matrix (Fin a') (Fin (a + a')) (AE F E), d'.e xᵀ = G.M'.co.e x) →
    ∀ (dd : Darboux (symp (cA σ) (-1 : AE F E) (incM F G.W.J) (dbl (incM F G.V'.J))) ((Fin a' × Fin (a + a')) ⊕ (Fin a' × Fin (a + a')))),
    IsDblCoord (cA σ) (-1 : AE F E) (incM F G.W.J) (incM F G.V'.J) d' dd →
    ∀ θ : 𝓞 E, (θ : E) + σ θ = 1 →
    (∀ γ ∈ latAtV G.V' G.W v, Acts (evFin F v) (G.M'.co.rho B.ψ γ) (G.M'.vac v)
        (B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F G.V'.J) (incM F G.W.J) γ γ) • G.M'.vac v)) →
    (∀ w₁ ∈ latAtV G.V' G.W v, ∀ w₂ ∈ latAtV G.V' G.W v,
      Acts (evFin F v) (dd.rho B.ψ (Matrix.fromCols w₁ᵀ w₂ᵀ)) (boxFun (G.M'.vac v) (fun x => star (G.M'.vac v x)))
        (B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F G.W.J) (dbl (incM F G.V'.J))
          (Matrix.fromCols w₁ᵀ w₂ᵀ) (Matrix.fromCols w₁ᵀ w₂ᵀ)) • (boxFun (G.M'.vac v) (fun x => star (G.M'.vac v x))))) := by sorry
