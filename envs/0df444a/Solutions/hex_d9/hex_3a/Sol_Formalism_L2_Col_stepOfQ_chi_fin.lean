-- Prove2me | solution 1 for Formalism.L2.Col.stepOfQ_chi_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:55.903677+00:00
-- url     : https://prove2.me/submissions/890500db-75f4-44ba-bd94-f01adf3489ca

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Theorems.hex_cc.hex_f1.Thm_Formalism_L2_Col_chiQ_pow_eq_one
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn underPl)
open Formalism.UG
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {Θ : LevQFam E K n Q}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
variable (q : QLoc hc n Q Θ) (H : Subgroup (GLG E n SG))
variable {π : 𝓞 E} {T f : ℕ} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
variable (q : QLoc hc n Q Θ)
variable (hc n)
namespace Formalism.L2.Col
theorem _root_.solution (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ)
    (hQ : QOpen q) (hQT : ∀ P : Q, (T : 𝓞 F) ∉ (qv F P.1).asIdeal) (σ₀ : K →+* ℂ)
    (hlam : ∃ m : ℕ, 0 < m ∧ ∀ h, lam h ^ m = 1) (hchr : ∀ P : Q, ∃ m : ℕ, 0 < m ∧ ∀ k, q.chr P k ^ m = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ κ, (stepOfQ hc n Hw q hB hTπ hST hcard hSG hidx lam hQ hQT σ₀).chi κ ^ m = 1 := by
  classical
  obtain ⟨m1, hm1, h1⟩ := hlam
  choose m2 hm2 h2 using hchr
  refine ⟨m1 * ∏ P : Q, m2 P, Nat.mul_pos hm1 (Finset.prod_pos fun P _ => hm2 P), fun κ => ?_⟩
  show ((levTyp lam).comp (Subgroup.inclusion (levUQ_le q _)) κ * (chiQ q _ σ₀ κ)⁻¹) ^ _ = 1
  rw [mul_pow, inv_pow]
  have ha : ((levTyp lam).comp (Subgroup.inclusion (levUQ_le q _)) κ) ^ (m1 * ∏ P : Q, m2 P) = 1 := by
    show ((lam (levRed hc n ST SG _ (Subgroup.inclusion (levUQ_le q _) κ)))⁻¹) ^ _ = 1
    rw [inv_pow, pow_mul, h1, one_pow, inv_one]
  have hb : (chiQ q _ σ₀ κ) ^ (m1 * ∏ P : Q, m2 P) = 1 :=
    chiQ_pow_eq_one hc n Hw q σ₀ (κ : levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q) m2 h2 _
      (fun P => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem m2 (Finset.mem_univ P)) _)
  rw [ha, hb, inv_one, one_mul]
end Formalism.L2.Col
