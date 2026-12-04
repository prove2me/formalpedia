-- Prove2me | solution 1 for Formalism.L2.Col.chiQ_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:52.327642+00:00
-- url     : https://prove2.me/submissions/95faea50-6de6-46d0-94ef-350dbfd2f40d

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev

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
theorem _root_.solution (σ₀ : K →+* ℂ) (x : levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q) (m2 : Q → ℕ)
    (h2 : ∀ (P : Q) (k : q.U P), q.chr P k ^ m2 P = 1) (M : ℕ) (hM : ∀ P : Q, m2 P ∣ M) : chiQ q _ σ₀ x ^ M = 1 := by
  unfold chiQ
  rw [MonoidHom.finsetProd_apply, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun P _ => ?_
  obtain ⟨M', hM'⟩ := hM P
  rw [hM', pow_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_pow, h2, map_one, one_pow]
end Formalism.L2.Col
