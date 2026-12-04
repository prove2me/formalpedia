-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Bad.loc_iwa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:14:24.731832+00:00
-- url     : https://prove2.me/submissions/f0659ff8-23a0-4749-ab96-81dc552e1187

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_ThK_Dbl_Bad_idem_int
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThK_Dbl_Bad_idem_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_40.hex_47.Thm_GlobalTheory_ThK_Dbl_isPar_iff
import Theorems.hex_72.hex_a4.Thm_PositivityTheory_ThKG_Loc_Cone_at_idem
import Theorems.hex_44.hex_7a.Thm_PositivityTheory_ThKG_Loc_Cone_latHat_smul
import Theorems.hex_cc.hex_c4.Thm_PositivityTheory_ThKG_Loc_Cone_piInf_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Bad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc (idem)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {Y : Spc F E n} {B : Base F E} {v : Pl F} {r s : ℕ}
namespace GlobalTheory.ThK.Dbl.Bad
theorem _root_.solution {K : Subgroup (G2 σ Y)} (hK : IsStab2 B K) {a : G2 σ Y → ℝ} (ha : IsHgt K a) {x : G2 σ Y}
    (hx : At (evFin F v) (mat2 x - 1)) : ∃ p t k, IsPar p t ∧ k ∈ K ∧ At (evFin F v) (mat2 k - 1) ∧ x = p * k := by
  obtain ⟨p, t, hp, k, hk, rfl⟩ := ha.iwa x
  have h1 := idem_mul_self v
  let π : G2 σ Y →* G2 σ Y := MonoidHom.mk' (fun g => ⟨⟨Euler.cut (idem F v) (mat2 g), Euler.cut (idem F v) (mat2 g⁻¹),
    by rw [Euler.cut_mul h1, show mat2 g * mat2 g⁻¹ = 1 from g.1.mul_inv]; exact Euler.cut_one,
    by rw [Euler.cut_mul h1, show mat2 g⁻¹ * mat2 g = 1 from g.1.inv_mul]; exact Euler.cut_one⟩,
    Euler.cut_form h1 _ g.2⟩) fun g h => Subtype.ext (Units.ext (Euler.cut_mul h1 _ _).symm)
  have hπ : ∀ g, mat2 (π g) = (1 - idem F v) • 1 + idem F v • mat2 g := fun _ => rfl
  have h2 : ∀ g, mat2 (π g) - 1 = idem F v • (mat2 g - 1) := fun _ => Euler.cut_sub _
  refine ⟨π p, ⟨Euler.cut (idem F v) t.1, Euler.cut (idem F v) (t⁻¹).1,
    by rw [Euler.cut_mul h1, t.mul_inv]; exact Euler.cut_one, by rw [Euler.cut_mul h1, t.inv_mul]; exact Euler.cut_one⟩, π k, ?_,
    (hK _).2 ⟨fun w => ?_, fun z z' hz hz' k' hk' => ?_⟩, by rw [h2]; exact at_idem v _, ?_⟩
  · rw [isPar_iff] at hp ⊢
    change mat2 (π p) * _ = _ * Euler.cut (idem F v) t.1
    rw [hπ, Euler.cut, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hp,
      Matrix.one_mul, Matrix.mul_one]
  · have : (mat2 (π k)).map (piInf (B.emb w)) = 1 := by
      rw [eq_add_of_sub_eq (h2 k), Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
      exact add_eq_right.2 (Matrix.ext fun i j => piInf_idem _ v _)
    rw [this]; exact Commute.one_left _
  · obtain ⟨k₁, rfl, h3⟩ : ∃ k₁, k' = π k₁ ∧ k₁ ∈ ({k, k⁻¹} : Set (G2 σ Y)) := by
      rcases hk' with rfl | rfl
      exacts [⟨k, rfl, .inl rfl⟩, ⟨k⁻¹, (map_inv π k).symm, .inr rfl⟩]
    obtain ⟨b1, b2⟩ := ((hK k).1 hk).2 z z' hz hz' k₁ h3
    have i2 : ∀ u, evFin F u (1 - idem F v) ∈ u.adicCompletionIntegers F := fun u => by
      rw [map_sub, map_one]; exact sub_mem (one_mem _) (idem_int v u)
    rw [hπ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact ⟨add_mem (latHat_smul i2 hz) (latHat_smul (idem_int v) b1), add_mem (latHat_smul i2 hz') (latHat_smul (idem_int v) b2)⟩
  · rw [← map_mul]
    exact Subtype.ext (Units.ext (Euler.cut_eq.2 (idem_smul hx)).symm)
end GlobalTheory.ThK.Dbl.Bad
