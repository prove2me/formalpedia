-- Prove2me | Theorems.hex_1a.hex_5a.Thm_Formalism_L2_Ker_cp1EquivOn_ofQ
-- name    : Formalism.L2.Ker.cp1EquivOn_ofQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:03:34.542754+00:00
-- url     : https://prove2.me/theorems/1a5aa51c-602e-5903-96c1-d0d641a8e58c
-- title:
--   Ker: cp1 Equiv On of Q
-- statement:
--   The Ker construction uses the cp1 Equiv On of Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L279-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L279-L325

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
set_option maxHeartbeats 400000
open Classical

theorem Formalism.L2.Ker.cp1EquivOn_ofQ (hS : QSep Pr sel mu) (hT : 0 < Pr.T u) (hPr : Pr.Ok)
    (hOk : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2)
    (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
    (hPsi : ∀ al : L.β m2, PsiLaw Ch sel mu cst L m2 al b) (hPsiQ : ∀ al : L.β m2, PsiLawQ Ch sel mu cst L m2 al b) :
    Cp1EquivOn W Ch sel mu cst L (chTh W Ch sel mu cst A u m2) b hY := by sorry
