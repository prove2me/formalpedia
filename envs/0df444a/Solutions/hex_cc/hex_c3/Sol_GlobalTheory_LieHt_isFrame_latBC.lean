-- Prove2me | solution 1 for GlobalTheory.LieHt.isFrame_latBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:26:27.195055+00:00
-- url     : https://prove2.me/submissions/d5fa6766-c370-46e4-9e14-0ec37ec38e29

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFrameBaseChange
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieHt
namespace GlobalTheory.LieHt
theorem _root_.solution (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ)
    (L : Submodule (𝓞 K) (Fin m → K)) (r : ℕ) (v : Fin r → Fin m → K) (hv : IsFrame K L v) :
    IsFrame K' (latBC K' L) (fun j i => algebraMap K K' (v j i)) := by
  obtain ⟨hmem, hli, hsp⟩ := hv
  refine ⟨fun j => Submodule.subset_span ⟨v j, hmem j, rfl⟩, ?_, ?_⟩
  · exact linearIndependent_algebraMap_comp_iff.2 hli
  · have hle : latBC K' L ≤
        (Submodule.span K' (Set.range fun j i => algebraMap K K' (v j i))).restrictScalars (𝓞 K') := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hsp hx)
      refine (Submodule.mem_span_range_iff_exists_fun K').2 ⟨fun j => algebraMap K K' (c j), ?_⟩
      funext i
      rw [← hc]
      simp [Finset.sum_apply, Algebra.smul_def]
    intro y hy
    exact hle hy
end GlobalTheory.LieHt
