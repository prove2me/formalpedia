-- Prove2me | solution 1 for Formalism.L2.Col.mhl_locP_Pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:21.182518+00:00
-- url     : https://prove2.me/submissions/3508f397-5666-4eee-b7a1-a94112568701

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_b2.hex_e5.Thm_Formalism_L2_Col_mhl_intAt_iff_of_prV
import Theorems.hex_a4.hex_43.Thm_Formalism_L2_Col_mem_localization_globalLattice_iff
import Theorems.hex_fa.hex_10.Thm_Formalism_L2_Col_mhl_intAt_div
import Theorems.hex_bc.hex_c7.Thm_Formalism_L2_Col_mhl_intAt_unit
import Theorems.hex_65.hex_97.Thm_Formalism_L2_Col_mhl_prV_pullV_eta
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_Col_mhlA_inv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hov : IsOver v Pb) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (z : Fin n → E) :
    z ∈ localization₂ Pb.asIdeal (Formalism.UG.CS.globLat (x * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (stdLat E n)) ↔
      z ∈ localization₂ Pb.asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) ∧ ∀ i : Fin n, i.1 < k → redA Pb (pullV x z i) = 0 := by
  rw [mem_localization_globalLattice_iff, mem_localization_globalLattice_iff]
  have hs : cO E U.π ∉ Pb.asIdeal := fun h => U.hπP ((mem_conjP Pb U.π).2 h)
  have key : ∀ i, IntAtA Pb (pullV (x * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) z i) ↔
      IntAtA Pb (pullV x z i) ∧ (i.1 < k → redA Pb (pullV x z i) = 0) := by
    intro i
    rw [mhl_intAt_iff_of_prV hov (mhl_prV_pullV_eta hc v U.hπ0 k x z i)]
    unfold mhlDiag
    split_ifs with hik
    · rw [mhlA_inv, map_mul, mul_assoc, mhl_intAt_div U.hπ U.hπ0 U.hc U.hcπ, mhl_intAt_unit hs]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun _ => ?_⟩
        rw [mhl_redA_unit _ h1] at h2
        exact (mul_eq_zero.1 h2).resolve_left (mk_ne_zero hs)
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [mhl_redA_unit _ h1, h2 hik, mul_zero]⟩
    · rw [inv_one, map_one, one_mul]
      exact ⟨fun h => ⟨h, fun h' => absurd h' hik⟩, fun h => h.1⟩
  constructor
  · intro h
    exact ⟨fun i => ((key i).1 (h i)).1, fun i hi => ((key i).1 (h i)).2 hi⟩
  · rintro ⟨h1, h2⟩ i
    exact (key i).2 ⟨h1 i, h2 i⟩
end Formalism.L2.Col
