-- Prove2me | solution 1 for Formalism.L2.KerInert.K2.tieRat_recOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:23:57.230592+00:00
-- url     : https://prove2.me/submissions/cea8c6f2-95e5-4b54-8148-5e806094f952

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_eb.hex_0a.Thm_Formalism_L2_G_Cmp_ratMap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc0 : G.Consts} {Dx : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc0 Dx cX}
namespace Formalism.L2.KerInert.K2
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X) (t : KerEntTied ex) (Tw : TwForms D)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (ι : ℂ →+* Y.Kc) (σ : D.what₂.LL →+* X.G.Kf)
    (cmp : ∀ j, ((Tw.fm u μ).lat j).V →ₛₗ[σ] X.Fm j)
    (Rd : ∀ j, X.Lv.comp (j + 1) → (X.Pj (j + 1)).Tup →
      ((D.chTw u μ).cls (j + 1) → (D.chTw u μ).Y (j + 1) → ℂ) →ₛₗ[ι] XspC (X.Pj (j + 1)) Y.Kc)
    (e : ∀ j, ↥(Y.Rep j) ≃ (D.chTw u μ).cls j)
    (Sr : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Y.Kc) (hK : ∀ j < X.mm, (Tw.fm u μ).KRat j) :
    TieRat (recOf X Y t Tw u μ ι σ cmp Rd e Sr) := by
  intro j hj x
  change ((Tw.fm u μ).lat j).V at x
  obtain ⟨y, hy⟩ := hK j hj x
  show (Tw.fm u μ).emb (j + 1) (klRec Tw u μ j x) = (D.chTw u μ).K j ((Tw.fm u μ).emb j x)
  rw [klRec, Formalism.L2.G.Cmp.ratMap_eq _ _ _ _ x y (by exact hy)]
  exact hy
end Formalism.L2.KerInert.K2
