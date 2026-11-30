-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_int_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:44.436797+00:00
-- url     : https://prove2.me/submissions/d496e37b-90ca-4131-89b4-7291f13f986b

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8a.hex_61.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_int
import Theorems.hex_e3.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_formula_lattice_holds
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_prime_pow_smul_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (N r n : ℕ) (hn : 0 < n) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (φ : Fin n → Fin r) (hφ : Function.Injective φ)
    (hEx : ∀ lam : Fin n → ℤ, ∃ e, IsIsoProjSet (subOps (KK O) Lt S φ) {lam} e)
    (d : Fin N → ℕ) (T : Set (Fin n → ℤ)) (e : Module.End (KK O) (MvPolynomial (Fin N × Fin r) (KK O)))
    (he : IsIsoProjSet (subOps (KK O) Lt S φ) T e) (e1 : ℕ)
    (he1 : N0 n * Nat.log p (2 * degIn d S + n - 1) ≤ e1) :
    ∀ F ∈ Pol (KK O) r d,
      (F ∈ IntPol O (Fin N × Fin r) → ((p : KK O) ^ e1) • e F ∈ IntPol O (Fin N × Fin r)) ∧
      (InBB (O := O) p F → InBB (O := O) p (((p : KK O) ^ e1) • e F)) := by
  obtain ⟨-, hLat⟩ := integral_formula_lattice_holds p n' O S0 hG
  obtain ⟨-, hst, BBs, hBB, hd⟩ := hLat r (Fin N) Lt
  obtain ⟨hFG1, hMQ1, hFG2, hMQ2⟩ := hd d
  obtain ⟨-, hint⟩ := subOps_int D p n' O S0 hG N r n hn Lt S φ hφ hEx d T e he
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he1
  have hup : ∀ (L : Submodule O (MvPolynomial (Fin N × Fin r) (KK O))) (y : MvPolynomial (Fin N × Fin r) (KK O)),
      ((p : KK O) ^ (N0 n * Nat.log p (2 * degIn d S + n - 1))) • y ∈ L → ((p : KK O) ^ e1) • y ∈ L := by
    intro L y hy
    rw [← prime_pow_smul_cast] at hy ⊢
    rw [hj, add_comm, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ hy
  intro F hF
  refine ⟨fun hFL => hup _ _ (hint _ (fun u hu G hGL => (hst S u hu).1 G hGL) hFG1 hMQ1 F hF hFL), fun hFL => ?_⟩
  rw [← hBB]
  exact hup _ _ (hint BBs (fun u hu G hGL => (hBB _).2 ((hst S u hu).2 G ((hBB _).1 hGL))) hFG2 hMQ2 F hF
    ((hBB _).2 hFL))
end Formalism.MainNotions.G.CountingStatementReduction
