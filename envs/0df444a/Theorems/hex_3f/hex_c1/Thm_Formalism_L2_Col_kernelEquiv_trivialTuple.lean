-- Prove2me | Theorems.hex_3f.hex_c1.Thm_Formalism_L2_Col_kernelEquiv_trivialTuple
-- name    : Formalism.L2.Col.kernelEquiv_trivialTuple
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:36:28.232009+00:00
-- url     : https://prove2.me/theorems/3fc1964b-6626-560b-b876-b05a85376227
-- title:
--   Col: kernel Equiv trivial Tuple
-- statement:
--   The Col construction uses the kernel Equiv trivial Tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KernelEquivTrivialTuple.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KernelEquivTrivialTuple.lean#L45-L57

import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_0a.hex_a6.Def_Formalism_LocalToGlobal_Columns_KernelEquivTrivialTuple
import Theorems.hex_7d.hex_1a.Thm_Formalism_L2_Ker_exceptional_primes_trivial_tuple
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  (cst : LocCst X (rowSG Pr sel (mu0 X.F X.E X.K S))) (Am : Amb X) (u : Pr.Word) (m2 : ℕ)

theorem Formalism.L2.Col.kernelEquiv_trivialTuple (hX : X.Ok) (hPr : Pr.Ok) (hm : m2 + 1 < R.m) (hTh : ThHyp W Ch sel (mu0 X.F X.E X.K S) cst Am u m2) {G : ChGlob X R.m}
    (hL : (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2).Ok Ch sel (mu0 X.F X.E X.K S) cst G m2)
    (hXi : ∀ i, i < m2 → ∀ (al : (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2).β i)
      (be : (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2).β (i + 1)),
      XiLaw Ch sel (mu0 X.F X.E X.K S) cst (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2) i al be)
    (hPsi : ∀ al, PsiLaw Ch sel (mu0 X.F X.E X.K S) cst (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2) m2 al
      (oneAl Λ sel (mu0 X.F X.E X.K S) m2 (m2 + 1) le_rfl))
    (hF : FixE (R := R) Λ m2) (hTop : RefKEquiv W Λ Ch sel (mu0 X.F X.E X.K S) cst (exceptional_primes_trivial_tuple sel S) m2 Am u (m2 + 1)) :
    XiEquiv W Λ Ch sel (mu0 X.F X.E X.K S) cst Am u
      (refXi1 Ch sel (mu0 X.F X.E X.K S) cst (oneIdx Λ (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2) (exceptional_primes_trivial_tuple sel S) m2
        (oneAl Λ sel (mu0 X.F X.E X.K S) m2) u) := by sorry
