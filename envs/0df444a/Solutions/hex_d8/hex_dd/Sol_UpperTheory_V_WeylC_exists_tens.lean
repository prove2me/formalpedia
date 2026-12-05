-- Prove2me | solution 1 for UpperTheory.V.WeylC.exists_tens
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:03.238242+00:00
-- url     : https://prove2.me/submissions/2ff2e6fc-6f62-4dfb-b4fb-0d2aea748433

import Mathlib
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
import Definitions.hex_5c.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IrrSub
import Definitions.hex_58.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetRect
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_CuspRep_qdet_shift
import Theorems.hex_e4.hex_a8.Thm_UpperTheory_V_WeylC_eOf_fac
import Theorems.hex_74.hex_5a.Thm_UpperTheory_V_WeylC_eOf_piK
import Theorems.hex_a5.hex_58.Thm_UpperTheory_V_WeylC_exists_irr
import Theorems.hex_9a.hex_65.Thm_UpperTheory_V_WeylC_isReg_fac
import Theorems.hex_84.hex_8f.Thm_UpperTheory_V_WeylC_isReg_piK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution [IsTotallyComplex E] (P : Weyl.Pre a) (hP : 0 < P.d) (ν : Fin a → ℂ) (hν : P.HasWt ν) (N : ℕ) :
    ∃ Ξ : AlgRep E a, Ξ.d ≤ P.d ^ Fintype.card (E →+* ℂ) ∧
      ∀ τ u, Formalism.REAL.qdet (eOf Ξ.mat τ) u = (∏ k : Fin a, (u - N - (k : ℂ) + ν k)) • 1 := by
  classical
  let e : ((E →+* ℂ) → Fin P.d) ≃ Fin (P.d ^ Fintype.card (E →+* ℂ)) := Fintype.equivFinOfCardEq (by simp)
  let r := Matrix.reindexAlgEquiv ℂ ℂ e
  let ρ : GL (Fin a) (Cinf E) →* Matrix _ _ ℂ :=
    (r.toAlgHom.toMonoidHom.comp piK).comp (MonoidHom.pi fun τ : E →+* ℂ => fac P N τ)
  have hr := isReg_piK (fun τ : E →+* ℂ => isReg_fac P N τ)
  refine exists_irr (pow_pos hP _) ρ (fun i j => hr _ _) _ fun τ u => ?_
  have h1 : eOf ρ τ = fun i j => (r.toAlgHom.comp (intersection_update_fsHerm_neg_one τ))
      (P.E i j + (if i = j then algebraMap ℂ _ (-(N : ℂ)) else 0)) := by
    funext i j
    have h2 : eOf ρ τ i j = r (eOf (fun y => piK fun t : E →+* ℂ => fac P N t y) τ i j) := rfl
    rw [h2, eOf_piK (fun τ => isReg_fac P N τ) (fun τ => map_one _), Finset.sum_eq_single τ]
    · rw [eOf_fac, if_pos rfl]; rfl
    · intro t _ ht
      rw [eOf_fac, if_neg ht, map_zero]
    · simp
  rw [h1, ← map_qdet, qdet_shift, hν, map_smul, map_one]
  simp only [sub_eq_add_neg]
