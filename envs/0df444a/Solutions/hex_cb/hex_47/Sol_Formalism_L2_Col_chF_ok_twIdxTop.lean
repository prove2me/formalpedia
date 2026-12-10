-- Prove2me | solution 1 for Formalism.L2.Col.chF_ok_twIdxTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:47.083901+00:00
-- url     : https://prove2.me/submissions/a10f8977-6ed9-4ea5-84f2-eef699979f55

import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Theorems.hex_ee.hex_ec.Thm_Formalism_L2_Col_thetaOpen_finIdx
import Theorems.hex_75.hex_34.Thm_Formalism_L2_Col_thetaOpen_root
import Theorems.hex_3a.hex_08.Thm_Formalism_L2_Col_thetaOpen_twIdxTop
import Theorems.hex_05.hex_f3.Thm_Formalism_L2_Col_chF_ok_of_finIdx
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ)
  (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hc : cst.Ok) (hQg : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (hΘ : ∀ j, m2 + 1 < j → ThetaOpen (Θt j))
    (u : Pr.Word) (j : ℕ) : (chF W sel mu (twIdxTop Ch sel mu cst m2 Λt Θt) u j).Ok :=
  chF_ok_of_finIdx (W := W) (sel := sel) (mu := mu) (L := twIdxTop Ch sel mu cst m2 Λt Θt) hX u j
    (fun b P => thetaOpen_finIdx _ (thetaOpen_twIdxTop Ch sel mu cst m2 Λt Θt hc hQg hΘ j b) P)
    (fun b c => thetaOpen_root _ (thetaOpen_twIdxTop Ch sel mu cst m2 Λt Θt hc hQg hΘ j b) c)
end Formalism.L2.Col
