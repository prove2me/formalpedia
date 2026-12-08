-- Prove2me | Theorems.hex_2f.hex_98.Thm_Formalism_L2_Ker_idxC_ok
-- name    : Formalism.L2.Ker.idxC_ok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:14:34.232055+00:00
-- url     : https://prove2.me/theorems/2f980ca2-4282-5178-b250-80a7fd65bd45
-- title:
--   Ker: idx C ok
-- statement:
--   The Ker construction uses the idx C ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivOf.lean#L41-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivOf.lean#L41-L84

import Mathlib
import Definitions.hex_f6.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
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
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m)
variable {Λ Ch sel S Gc}

theorem Formalism.L2.Ker.idxC_ok {n m2 : ℕ} (hm : R.m = m2 + 2) (hn : 1 ≤ n) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (hG : GlobTied Ch Gc) (H : IdxHyp Λ Ch sel S Gc n m2) :
    (idxC Λ sel S m2).Ok Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) Gc m2 := by sorry
