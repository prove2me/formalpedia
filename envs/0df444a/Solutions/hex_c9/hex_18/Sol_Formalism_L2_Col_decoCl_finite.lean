-- Prove2me | solution 1 for Formalism.L2.Col.decoCl_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:13.545142+00:00
-- url     : https://prove2.me/submissions/0d9c2e76-ab19-4be6-b87c-f4b771c4a6e6

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_11.Thm_Formalism_L2_Col_DecoSet_finite_orbits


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
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hE : PosStar E) : Finite (DecoCl n ST SG H) := by
  have h := DecoSet.finite_orbits (ST := ST) (SG := SG) (n := n) hE ((⊤ : Subgroup (UF E n)).prod H)
    (fun g => ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩)
  have hrel : ∀ d d' : DecoSet E n ST SG,
      (MulAction.orbitRel ((⊤ : Subgroup (UF E n)).prod H) (DecoSet E n ST SG)) d d' →
      (MulAction.orbitRel (UF E n × H) (DecoSet E n ST SG)) d d' := by
    intro d d' hdd
    obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.1 hdd
    exact MulAction.orbitRel_apply.2 ⟨(a.1.1, ⟨a.1.2, a.2.2⟩), ha⟩
  refine Finite.of_surjective (Quotient.map' (s₁ := MulAction.orbitRel ((⊤ : Subgroup (UF E n)).prod H) (DecoSet E n ST SG))
    (s₂ := MulAction.orbitRel (UF E n × H) (DecoSet E n ST SG)) id hrel) ?_
  intro c
  induction c using Quotient.inductionOn' with
  | h d => exact ⟨Quotient.mk'' d, rfl⟩
end Formalism.L2.Col
