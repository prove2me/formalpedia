-- Prove2me | solution 1 for Formalism.L2.G.Cmp.htupW_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:30.729617+00:00
-- url     : https://prove2.me/submissions/34d4ca15-3674-44a0-b2c3-585b04944d70

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Theorems.hex_c0.hex_f6.Thm_Formalism_L2_G_Cmp_tens_span
import Theorems.hex_d2.hex_af.Thm_Formalism_L2_G_Cmp_htenW_rat
import Theorems.hex_5c.hex_e1.Thm_Formalism_MainNotions_G_LatticeSystems_je_dom
import Theorems.hex_ab.hex_0f.Thm_Formalism_MainNotions_G_LatticeSystems_lb_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (L : G.P.Tup) (hB : RatBasisAt G e L) :
    G.P.HtupW L ≤ Submodule.span G.O {ξ | ξ ∈ G.P.HtupW L ∧ RatX G e ξ} := by
  choose g hg using hB
  have hdef : G.P.HtupW L = Submodule.span G.O {X | ∃ F : ∀ v, Pol G v,
      (∀ v, F v ∈ HtenW G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (L v)) ∧
        X = ∏ v, G.P.vEmb v (F v)} := rfl
  conv_lhs => rw [hdef]
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  have hv : ∀ v, (HtenW G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (L v)) ≤
      Submodule.span G.O {z | (z ∈ HtenW G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (L v)) ∧
        ∃ Q : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) LL, map e Q = z} := by
    intro v
    have e1 : (fun s : Fin (G.P.n' v) => extO G.O (G.P.ι v) (G.P.σ v) s.val (L v)) =
        fun s => colSpan G.O ((g v s : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) LL).map e) := funext (hg v)
    rw [e1]
    exact htenW_rat e (lb_inj G v) (G.P.lam0 v) (je_dom G v) (g v)
  have h1 := tens_span (O := G.O) (Y := G.P.Xsp) (X := fun v => Pol G v)
    (fun v => (G.P.vEmb v).toLinearMap.restrictScalars G.O)
    (fun v => HtenW G.O (G.P.lam0 v) fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (L v))
    (fun v x => ∃ Q : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) LL, map e Q = x)
    hv F hF
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨F', hF', rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hdef]
    exact Submodule.subset_span ⟨F', fun v => (hF' v).1, rfl⟩
  · choose Q hQ using fun v => (hF' v).2
    refine ⟨∏ v, rename (fun x => (⟨v, x⟩ : Σ v : Fin G.P.nV, Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1)))) (Q v), ?_⟩
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    show map e (rename _ (Q v)) = rename _ (F' v)
    rw [map_rename, hQ]
end Formalism.L2.G.Cmp
