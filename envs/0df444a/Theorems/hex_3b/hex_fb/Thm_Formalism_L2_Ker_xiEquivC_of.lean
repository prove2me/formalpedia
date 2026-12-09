-- Prove2me | Theorems.hex_3b.hex_fb.Thm_Formalism_L2_Ker_xiEquivC_of
-- name    : Formalism.L2.Ker.xiEquivC_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:25:42.199012+00:00
-- url     : https://prove2.me/theorems/3bfb281e-d5c0-57a1-a9e1-bdce59568d7a
-- title:
--   Ker: xi Equiv C of
-- statement:
--   The Ker construction uses the xi Equiv C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivCOf.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivCOf.lean#L18-L28

import Mathlib
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
import Definitions.hex_0a.hex_a6.Def_Formalism_LocalToGlobal_Columns_KernelEquivTrivialTuple
import Definitions.hex_d8.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m) (Am : Amb X) (u : Pr.Word)

theorem Formalism.L2.Ker.xiEquivC_of {n m2 : ℕ} (hm : R.m = m2 + 2) (hn : 1 ≤ n) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (hG : GlobTied Ch Gc) (H : IdxHyp Λ Ch sel S Gc n m2)
    (hTh : ThHyp W Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) Am u m2)
    (hXi : ∀ i, i < m2 → ∀ (al : (idxC Λ sel S m2).β i) (be : (idxC Λ sel S m2).β (i + 1)),
      XiLaw Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) (idxC Λ sel S m2) i al be)
    (hPsi : ∀ al : (idxC Λ sel S m2).β m2, PsiLaw Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) (idxC Λ sel S m2) m2 al (alC Λ sel S m2 (m2 + 1) le_rfl))
    (hF : FixE (R := R) Λ m2)
    (hTop : RefKEquiv W Λ Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) (exceptional_primes_trivial_tuple sel S) m2 Am u (m2 + 1)) :
    XiEquiv W Λ Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) Am u
      (refXi1 Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) (idxC Λ sel S m2) (exceptional_primes_trivial_tuple sel S) m2 (alC Λ sel S m2) u) := by sorry
