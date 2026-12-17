-- Prove2me | solution 1 for GlobalTheory.AscFin.EndsPf.Chr.coefX_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:06.820386+00:00
-- url     : https://prove2.me/submissions/b6788506-2705-4eaf-a43d-e6a35592d714

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_ef.hex_44.Thm_P2M_GlobalTheory_AscFin_EndsPf_Chr_ratV_smul__d35278a78869
import Theorems.hex_98.hex_7f.Thm_GlobalTheory_AscFin_EndsPf_Chr_pX_J
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf GlobalTheory.AscFin.EndsPf.Chr
open GlobalTheory.RowChain
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (J : Mx D S.rank ρ) (l : Fin ρ → D.host.E)
namespace GlobalTheory.AscFin.EndsPf.Chr
theorem _root_.solution (hl : ∀ a, l a ≠ 0) (hJ : d.jX = J ⬝ diagonal fun a => incA D (l a)) (n : GA D S)
    (z : Fin S₀.rank → D.host.E) (w : Fin S.rank → D.host.E) (t : D.host.E) (b : Fin ρ → AE D)
    (hz : d.i₀ *ᵥ z = t • w) (e2 : mt S n *ᵥ ratV w = ratV w + J *ᵥ b) :
    coefX d z n = incA D t • ((diagonal fun a => incA D (l a)⁻¹) *ᵥ b) := by
  have hzs : d.j0 *ᵥ ratV z = incA D t • ratV w := by
    rw [HypDec.j0, ← ratV_mulVec, hz, ratV_smul']
  rw [coefX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzs, Matrix.mulVec_smul, e2, smul_add, ← hzs,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, d.pX_j0, Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, pX_J d J l hl hJ]
end GlobalTheory.AscFin.EndsPf.Chr
