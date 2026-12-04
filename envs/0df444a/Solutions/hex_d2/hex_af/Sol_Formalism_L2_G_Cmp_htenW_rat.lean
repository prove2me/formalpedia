-- Prove2me | solution 1 for Formalism.L2.G.Cmp.htenW_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:31:02.287211+00:00
-- url     : https://prove2.me/submissions/ef2cb9d7-dfc1-48b4-87bc-f508f7f72372

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Theorems.hex_c0.hex_f6.Thm_Formalism_L2_G_Cmp_tens_span
import Theorems.hex_45.hex_6f.Thm_Formalism_L2_G_Cmp_dl_rat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {O Kf LL : Type} [CommRing O] [Field Kf] [Algebra O Kf] [Field LL] (e : LL →+* Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (hinj : Function.Injective (algebraMap O Kf)) {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hdom : ∀ s, Antitone (lamAt lam0 s)) (g : Fin n' → GL (Fin (m + 1)) LL) :
    HtenW O lam0 (fun s => colSpan O ((g s : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ≤
      Submodule.span O {z | z ∈ HtenW O lam0 (fun s => colSpan O ((g s : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ∧
        ∃ Q : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) LL, map e Q = z} := by
  have hdef : HtenW O lam0 (fun s => colSpan O ((g s : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) =
      Submodule.span O {P | ∃ F : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf,
        (∀ s, F s ∈ Dl0 O m (lamAt lam0 s) (colSpan O ((g s : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e))) ∧
          P = ∏ s, blockEmb Kf s (F s)} := rfl
  conv_lhs => rw [hdef]
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  have h1 := tens_span (O := O) (Y := MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
    (X := fun _ : Fin n' => MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (fun s => (blockEmb Kf s).toLinearMap.restrictScalars O)
    (fun s => Dl0 O m (lamAt lam0 s) (colSpan O ((g s : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)))
    (fun _ x => ∃ Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) LL, map e Q = x)
    (fun s => dl_rat e hinj m (lamAt lam0 s) (hdom s) (g s)) F hF
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨F', hF', rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hdef]
    exact Submodule.subset_span ⟨F', fun s => (hF' s).1, rfl⟩
  · choose Q hQ using fun s => (hF' s).2
    refine ⟨∏ s, blockEmb LL s (Q s), ?_⟩
    rw [map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    show map e (rename _ (Q s)) = rename _ (F' s)
    rw [map_rename, hQ]
end Formalism.L2.G.Cmp
