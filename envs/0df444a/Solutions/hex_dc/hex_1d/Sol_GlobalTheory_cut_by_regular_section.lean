-- Prove2me | solution 1 for GlobalTheory.cut_by_regular_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:21:56.933587+00:00
-- url     : https://prove2.me/submissions/27df0d58-9772-4e5a-b916-361cc96526a8

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_ideal_secIdeal
import Theorems.hex_b9.hex_7e.Thm_GlobalTheory_coe_support_secIdeal
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_cutHom_app
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_2e.hex_80.Thm_GlobalTheory_support_cut
import Theorems.hex_0d.hex_fc.Thm_P2M_GlobalTheory_surjective_cut__app_508cec775c78
import Theorems.hex_b6.hex_0d.Thm_P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_exists_cut_iso_pushforward_pullback
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_suppDim_cut_add_one_le
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_suppDim_cut_le
import Theorems.hex_96.hex_92.Thm_GlobalTheory_isZero_cut
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_interNum_cons_eq_interNum_cut
import Theorems.hex_fd.hex_75.Thm_GlobalTheory_exists_mem_mono_cutHom
import Theorems.hex_77.hex_d4.Thm_GlobalTheory_IsGenerated_exists_mono_cutHom
import Theorems.hex_59.hex_85.Thm_GlobalTheory_IsAmpleLB_exists_mono_cutHom
import Theorems.hex_b2.hex_96.Thm_GlobalTheory_IsAmpleLB_eventually_exists_mono_cutHom_pow
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (F : X.Modules)
    [IsFiniteQC F] {L : LB X} (hL : L.IsLB) :
    (∀ s : L.Sec,
      (∀ (i : L.ι) (V : X.Opens) (h : V ≤ L.U i) (t : Γ(twistZ F L (-1), V)),
        (cutHom F hL s).app V t = resG X h (s.f i) • zchartEquiv hL (-1) i h t) ∧
      (Mono (cutHom F hL s) ↔ ∀ x ∈ assPoints F, x ∈ nonzeroLocus s) ∧
      IsFiniteQC (cokernel (cutHom F hL s)) ∧
      support (cokernel (cutHom F hL s)) = support F \ nonzeroLocus s ∧
      ((secIdeal hL s).support : Set X) = (nonzeroLocus s : Set X)ᶜ ∧
      (∀ (W : X.affineOpens) (i : L.ι) (h : W.1 ≤ L.U i),
        (secIdeal hL s).ideal W = Ideal.span {resG X h (s.f i)}) ∧
      (∀ W : X.affineOpens, Function.Surjective ((cokernel.π (cutHom F hL s)).app W.1) ∧
        LinearMap.ker (appLinear (cokernel.π (cutHom F hL s)) W.1) =
          (secIdeal hL s).ideal W • ⊤) ∧
      Nonempty (cokernel (cutHom F hL s) ≅
        (Scheme.Modules.pushforward (secIdeal hL s).subschemeι).obj
          ((Scheme.Modules.pullback (secIdeal hL s).subschemeι).obj F)) ∧
      (Mono (cutHom F hL s) →
        (∀ (k : Type v) [Field k] [Algebra k Γ(X, ⊤)], FiniteCohTwists k F →
          FiniteCohTwists k (cokernel (cutHom F hL s)) ∧
          ∀ (d : ℕ) (P : Fin d → LB X), (∀ i, (P i).IsLB) →
            interNum k F (Fin.cons L P : Fin (d + 1) → LB X) =
              interNum k (cokernel (cutHom F hL s)) P) ∧
        suppDim (cokernel (cutHom F hL s)) + 1 ≤ suppDim F ∧
        (∀ d : ℕ, suppDim F ≤ (d + 1 : ℕ) → suppDim (cokernel (cutHom F hL s)) ≤ d) ∧
        (suppDim F ≤ 0 → IsZero (cokernel (cutHom F hL s))))) ∧
    (∀ (k : Type v) [Field k] [Infinite k] [Algebra k Γ(X, ⊤)] [Module k L.Sec]
      [IsScalarTower k Γ(X, ⊤) L.Sec] (W : Submodule k L.Sec),
        (∀ x : X, ∃ s ∈ W, x ∈ nonzeroLocus s) → ∃ s ∈ W, Mono (cutHom F hL s)) ∧
    (IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow hL n) s)) ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow hL n) s)) :=
  ⟨fun s => ⟨fun i _ h => cutHom_app F hL s i h, mono_cutHom_iff F hL s, isFiniteQC_cut F hL s,
      support_cut F hL s, coe_support_secIdeal hL s, ideal_secIdeal hL s,
      fun W => ⟨surjective_cutπ_app F hL s W, ker_cutπ_app F hL s W⟩,
      (exists_cut_iso_pushforward_pullback F hL s).elim fun e _ => ⟨e⟩,
      fun _ => ⟨fun _ _ _ h => ⟨h.cut hL s, fun _ _ hP => interNum_cons_eq_interNum_cut hL s hP h⟩,
        suppDim_cut_add_one_le F hL s, fun _ => suppDim_cut_le F hL s, isZero_cut F hL s⟩⟩,
    fun _ _ _ _ _ _ => exists_mem_mono_cutHom F hL,
    fun h => ⟨have ⟨n, hn, s, hs, _⟩ := h.exists_mono_cutHom F; ⟨n, hn, s, hs⟩,
      h.eventually_exists_mono_cutHom_pow F⟩⟩
end GlobalTheory
