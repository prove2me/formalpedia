-- Prove2me | Theorems.hex_07.hex_45.Thm_GlobalTheory_LvT_Built_TopEq_ker_xiOver
-- name    : GlobalTheory.LvT.Built.TopEq.ker_xiOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:40:31.555916+00:00
-- url     : https://prove2.me/theorems/074543b5-a009-5207-bd73-2959f22ca390
-- title:
--   Top Eq: ker xi Over
-- statement:
--   The Top Eq construction uses the ker xi Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KAtTopEquiv.lean#L44-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/KAtTopEquiv.lean#L44-L63

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TopEq
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
  {u : Pr.Word} {A : Amb X}

theorem GlobalTheory.LvT.Built.TopEq.ker_xiOver (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) (hT : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    {j : ℕ} (h : j = R.m) (al : L.β (m2 + 1)) {Λ : LevFam X.E X.K (R.N j) Pr.vGs}
    {Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))}
    (hΛ : Λ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levG j) (hΘ : Θ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levQ j)
    (g : FrmG (L.levG (m2 + 1) al) (L.levQ (m2 + 1) al)) (g' : FrmG Λ Θ) (p : ChPt (R := R) sel mu u (m2 + 1))
    {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N) (p' : ChPt (R := R) sel mu u j) :
    GlobalTheory.KerT.ker W Ch sel mu cst A u (m2 + 1) j (g • p).deco.1.N (frsF sel mu (g • p)) (g' • p').deco.1.N (frsF sel mu (g' • p'))
                 (xiOver Ch sel mu cst m2 h (g • p) ((fun v => g.1.1 v) '' Y) (g' • p')) =
      frmRho (colValF W sel mu u j) _ _ g' ∘ₗ
        GlobalTheory.KerT.ker W Ch sel mu cst A u (m2 + 1) j p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p')
          (xiOver Ch sel mu cst m2 h p Y p') ∘ₗ frmRho (colValF W sel mu u (m2 + 1)) _ _ g⁻¹ := by sorry
