-- Prove2me | solution 1 for GlobalTheory.CrisInj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:53:00.073436+00:00
-- url     : https://prove2.me/submissions/dcf61286-ec9b-4073-8a1f-05869fc66a1a

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Theorems.hex_f3.hex_35.Thm_GlobalTheory_CrisInj_li_of_frac
import Theorems.hex_c4.hex_a3.Thm_GlobalTheory_CrisInj_exists_coord
import Theorems.hex_18.hex_26.Thm_GlobalTheory_CrisInj_injective_abstract
import Theorems.hex_56.hex_96.Thm_GlobalTheory_CrisInj_exists_frac
import Theorems.hex_88.hex_38.Thm_GlobalTheory_AcrisK_exists_pow_mul
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisInj
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.CrisInj
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (B : Type) [CommRing B] [Algebra ↥(K0 K) B] (j : Per.Acris l →+* B),
    Function.Injective j → ∀ Λ : GlobalTheory.AcrisK.BK K →+* ↥K.1 ⊗[↥(K0 K)] B,
    (∀ c : ↥K.1, Λ (inK K c) = c ⊗ₜ[↥(K0 K)] (1 : B)) →
    (∀ a : Per.Acris l, Λ (toB K (inC K a)) = (1 : ↥K.1) ⊗ₜ[↥(K0 K)] j a) → Function.Injective Λ := by
  intro l _ K B _ _ j hj Λ h1 h2
  exact injective_abstract (inC K) (inI K) (toB K) (oK K) (inK K) (inK_oK K)
    (Module.Free.chooseBasis (W0 K) ↥(OL K))
    (li_of_frac (W := W0 K) (oK K) (IsFractionRing.injective ↥(OL K) ↥K.1) (thetaW_injective K) (exists_frac K) _
      (Module.Free.chooseBasis (W0 K) ↥(OL K)).linearIndependent)
    (fun z => (exists_coord (A := Per.Acris l) (Module.Free.chooseBasis (W0 K) ↥(OL K)) z).imp fun a ha =>
      ha.trans (Finset.sum_congr (M := CK K) rfl fun i _ => GlobalTheory.AcrisK.tmul_eq K _ _))
    (l : GlobalTheory.AcrisK.BK K) (isUnit_l K) exists_pow_mul j hj Λ h1 h2
end GlobalTheory.CrisInj
