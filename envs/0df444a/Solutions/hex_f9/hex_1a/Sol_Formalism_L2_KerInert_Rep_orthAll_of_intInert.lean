-- Prove2me | solution 1 for Formalism.L2.KerInert.Rep.orthAll_of_intInert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:08:53.041521+00:00
-- url     : https://prove2.me/submissions/043d67b9-89d4-4c4d-b980-0509117a8d93

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
import Theorems.hex_fe.hex_12.Thm_Formalism_L2_KerInert_Rep_orthAll_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Rep
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC Frm thA thFOf)
open Formalism.MainNotions.FormalGroupSystem (Sys)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert.Rep
theorem _root_.solution (hInt : Formalism.L2.KerInert.IntInert) {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf]
    (E : Formalism.L2.G.Pend.CEmbC X.G) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
    (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
    (F : ∀ j, X.Lt j → X.Lt (j + 1) →
      MvPowerSeries (D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (χ : IdE D → ℂ) (hχ : IsChi D χ) (h5 : 5 ≤ p) (hin : jacobiSym (-(D.host.d : ℤ)) p = -1)
    (lam : Qbar →+* ℂ_[p]) (c : ℂ_[p]) (g2 g3 s2 ε : MaximalUnramifiedExtension p)
    (S : ∀ j, X.Lt j → X.Lt (j + 1) →
      (D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) →
      (D.what₂.Tau × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) → ℂ_[p])
    (hComb : CombAt X hfin D large₂ Lg' F B.tor (B.eNat χ) lam) (hFr : FrameHyp X E hfin D pos large₂ Lg' F S lam c)
    (hD : DictInt D lam B.tor.abelian₂ c g2 g3 s2 ε) :
    OrthAll X E hfin pos (fun j La La' => linSub (S j La La') (F j La La')) g2 g3 s2 ε :=
  orthAll_of X E hfin D pos large₂ Lg' F B.tor (B.eNat χ) lam c g2 g3 s2 ε
    (fun N N' L L' hA => hInt D cc δ B hcc hδ χ hχ p h5 hin lam N N' L L' hA) S hComb hFr hD
end Formalism.L2.KerInert.Rep
