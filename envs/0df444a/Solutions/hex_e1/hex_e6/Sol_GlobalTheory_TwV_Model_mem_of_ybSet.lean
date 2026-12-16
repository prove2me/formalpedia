-- Prove2me | solution 1 for GlobalTheory.TwV.Model.mem_of_ybSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:26:26.892508+00:00
-- url     : https://prove2.me/submissions/f9f4bbbd-97c4-4166-8568-d28693dfcb51

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_TwV_Model_sameCoset_iff
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Model
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}
variable {X : Fields} {Pr : Primes X} {R : Ranks} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {w : Pr.Word}
namespace GlobalTheory.TwV.Model
theorem _root_.solution {j : ℕ} (p : ChPt (R := R) sel mu w j) {Yb : Set (Sp X.E (R.N j))} (h : Yb ∈ ybSet sel mu cst p.deco.1.N) :
    ∃ y ∈ Yb, ∀ z, z ∈ Yb ↔ ∀ P, SameCoset sel mu cst P ((frsF sel mu p P).symm z) ((frsF sel mu p P).symm y) := by
  obtain ⟨y, -, rfl⟩ := h
  refine ⟨y, ?_, fun z => ?_⟩
  · show y - y ∈ locLat (rowSG Pr sel mu) p.deco.1.N _
    rw [sub_self]
    exact Submodule.zero_mem _
  · show z - y ∈ locLat (rowSG Pr sel mu) p.deco.1.N _ ↔ _
    unfold locLat
    rw [Submodule.mem_iInf]
    refine forall_congr' fun P => ?_
    rw [Submodule.mem_comap, sameCoset_iff]
    rfl
end GlobalTheory.TwV.Model
