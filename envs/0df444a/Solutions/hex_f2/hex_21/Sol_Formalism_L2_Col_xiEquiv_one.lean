-- Prove2me | solution 1 for Formalism.L2.Col.xiEquiv_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:42.886641+00:00
-- url     : https://prove2.me/submissions/fcb46c74-fc10-4041-ae2b-a366293d173e

import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_0a.hex_a6.Def_Formalism_LocalToGlobal_Columns_KernelEquivTrivialTuple
import Theorems.hex_75.hex_03.Thm_Formalism_L2_Col_refKEquiv_above
import Theorems.hex_ee.hex_9b.Thm_Formalism_L2_Col_refKEquiv_of_mat
import Theorems.hex_6f.hex_79.Thm_Formalism_L2_Col_referenceKernelEquiv_of_lastComponent
import Theorems.hex_ea.hex_74.Thm_Formalism_L2_Col_xiEquiv_of_refK
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {hQ : QE sel (mu : Chr X.F X.E X.K) = ∅} {m2 : ℕ} {Am : Amb X} {u : Pr.Word}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hF : FixE (R := R) Λ m2)
    (hM : MatEquiv W Ch sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) (chTh W Ch sel mu cst Am u m2))
    (hY : YbHyp (R := R) sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) u m2 (oneAl Λ sel mu m2 (m2 + 1) le_rfl))
    (h1 : Cp1EquivOn W Ch sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) (chTh W Ch sel mu cst Am u m2)
      (oneAl Λ sel mu m2 (m2 + 1) le_rfl) hY)
    (hTop : RefKEquiv W Λ Ch sel mu cst hQ m2 Am u (m2 + 1)) :
    XiEquiv W Λ Ch sel mu cst Am u
      (refXi1 Ch sel mu cst (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2) hQ m2 (oneAl Λ sel mu m2) u) := by
  refine xiEquiv_of_refK fun i => ?_
  rcases lt_trichotomy i m2 with h | h | h
  · exact refKEquiv_of_mat h hM
  · subst h
    exact referenceKernelEquiv_of_lastComponent hX hPr hF hY h1
  · rcases Nat.lt_or_ge (m2 + 1) i with h' | h'
    · exact refKEquiv_above h'
    · have e : i = m2 + 1 := by omega
      subst e
      exact hTop
end Formalism.L2.Col
