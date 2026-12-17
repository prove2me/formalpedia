-- Prove2me | solution 2 for GlobalTheory.LogBasis.mem_span_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:36:11.958475+00:00
-- url     : https://prove2.me/submissions/4b7fcf87-b2e2-450a-9d48-f54a09832a13

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequenceExtendCoords
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_IsCoverHalf_dvd
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.LogBasis
namespace GlobalTheory.LogBasis
theorem _root_.solution {R : Type} [CommRing R] (d : Derivation ℤ R R) {p : R} (h : p ∣ d p) :
    ∀ r ∈ Ideal.span {p}, d r ∈ Ideal.span {p} := by
  intro r hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [Ideal.mem_span_singleton, d.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (Dvd.dvd.mul_left h c) (dvd_mul_right _ _)
end GlobalTheory.LogBasis
