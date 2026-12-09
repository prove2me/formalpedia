-- Prove2me | solution 1 for Formalism.L2.Col.tud_rep_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:37:51.970707+00:00
-- url     : https://prove2.me/submissions/88ec1639-66ca-4e35-8357-444cd8afa29b

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_05.hex_b5.Thm_Formalism_L2_Col_modP_mk_rep
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) {n : ℕ} [NeZero n]
  {cls : Type} (s : cls → DecoSet X.E n (Pr.vT u) Pr.vGs) (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (c : cls) (z : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c))) :
    modP.rep (tiePr hc hPr σ₀ u s Q P c z) - (tieInv hPr u P * cO X.E (Pr.piT u)) • z.1 ∈ P.1.asIdeal • (s c).1.N := by
  have hm : tieInv hPr u P • cO X.E (Pr.piT u) • z.1 ∈ (s c).1.N :=
    (s c).1.N.smul_mem _ ((s c).2.smul_Lsh_mem_N (sepElt_of_ok hPr u).conj ((tie_Ld_eq hc σ₀ u s Q c) ▸ z.2))
  have h1 : modP.mk P.1 (s c).1.N ⟨modP.rep (tiePr hc hPr σ₀ u s Q P c z), modP.rep_mem _⟩ =
      modP.mk P.1 (s c).1.N ⟨_, hm⟩ := (modP.mk_rep _).trans rfl
  rw [mul_smul]
  exact (lv_mk_eq_iff P.1 _ _).1 h1
end Formalism.L2.Col
