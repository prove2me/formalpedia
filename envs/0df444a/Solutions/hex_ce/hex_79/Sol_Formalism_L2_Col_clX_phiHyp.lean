-- Prove2me | solution 1 for Formalism.L2.Col.clX_phiHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:53.831834+00:00
-- url     : https://prove2.me/submissions/df636602-9330-4602-b0e6-5e0abfd81959

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_20.hex_8f.Thm_Formalism_L2_Col_ranks_frame_inequalities
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hB : OcbBase Ch sel mu cst m2) {i : ℕ} (hi : i < m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) :
    PhiGSLawHyp P.1 (qOf P.1) R.k R.rS R.r R.t (i + 1) (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) := by
  obtain ⟨hk0, hr0, hN0, ht0⟩ := ranks_frame_inequalities R hB.hm (j := i) (by omega)
  obtain ⟨hk1, -, hN1, -⟩ := ranks_frame_inequalities R hB.hm (j := i + 1) (by omega)
  exact ⟨ciQ_mem P.1, ciQ_notMem_sq hB.hX hB.hPr hP, by omega, hk0, hk1, hr0, ht0, by rw [Nat.add_sub_cancel]; exact hN0.symm,
    hN1.symm⟩
end Formalism.L2.Col
