-- Prove2me | solution 1 for GlobalTheory.UnipVol.intOff_volN_Cbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:54.774531+00:00
-- url     : https://prove2.me/submissions/e92f55e5-61e8-4c05-86fd-e0d20f9128be

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_25.hex_95.Thm_GlobalTheory_UnipVol_intOff_volN_inv
import Theorems.hex_c4.hex_55.Thm_GlobalTheory_KerTie_sNum_qOf_rowSG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
namespace GlobalTheory.UnipVol
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ∀ u μ (i : ℕ) (P : rowSG t.Pr t.sel (t.tup μ)) (h : AutY t.X D.R (i + 1)), IntOff (t.O u μ).S (t.seam.σ₀ (Loc.volN t.X.K (Loc.Cbe (Jat (Pr := t.Pr) (t.cst μ).sharp (i + 1) P.1) h) (Loc.N1 t.X.E (D.R.N (i + 1)) (cOf D.R (i + 1)) ⊓ stabL t.X.E _ (lamYat (Pr := t.Pr) (i + 1) P.1)))⁻¹) := by
  intro D L hT Gi Gl K Y cX ex t u μ i P h
  exact intOff_volN_inv _ (GlobalTheory.KerTie.sNum_qOf_rowSG D L hT Gi Gl K Y cX ex t u μ P) _ _ _
end GlobalTheory.UnipVol
