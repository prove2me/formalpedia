-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:50.164027+00:00
-- url     : https://prove2.me/submissions/c0104082-d569-4da7-8eef-9075402f11e2

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_c5.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_latS_mulLat
import Theorems.hex_aa.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_map_inv_mul
import Theorems.hex_bb.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_inv
import Theorems.hex_82.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_yloc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) {Lb L1 L2 : Submodule (𝓞 E) (Fin n → E)}
    (y1 y2 : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hy1 : ∀ x, x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F L1 ↔ ((y1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F Lb)
    (hy2 : ∀ x, x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F L2 ↔ ((y2⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F Lb)
    (g : GL (Fin n) E)
    (hle : latS (F := F) (v.adicCompletion F) (intV E v) (mulLat (g : Matrix (Fin n) (Fin n) E) L2) ≤
      latS (F := F) (v.adicCompletion F) (intV E v) L1)
    (hge : latS (F := F) (v.adicCompletion F) (intV E v) L1 ≤
      latS (F := F) (v.adicCompletion F) (intV E v) (mulLat (g : Matrix (Fin n) (Fin n) E) L2)) :
    bc (prV (E := E) v) (y1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) g * y2) ∈
      stabGL (latS (F := F) (v.adicCompletion F) (intV E v) Lb) := by
  intro x
  have hG : ((bc (prV (E := E) v) (y1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) g * y2) : GL (Fin n) _) :
      Matrix (Fin n) (Fin n) _) *ᵥ x = ((bc (prV (E := E) v) y1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
        (((g : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (v.adicCompletion F))) *ᵥ
          (((bc (prV (E := E) v) y2 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x)) := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  rw [hG]
  have hY2 : ∀ w, w ∈ latS (F := F) (v.adicCompletion F) (intV E v) Lb ↔
      ((bc (prV (E := E) v) y2 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ w ∈ latS (F := F) (v.adicCompletion F) (intV E v) L2 := by
    intro w
    rw [rlv_yloc v y2 hy2, mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
  constructor
  · intro hx
    refine (rlv_yloc v y1 hy1 _).1 (hle ?_)
    exact rlv_latS_mulLat v _ L2 _ ((hY2 x).1 hx)
  · intro hx
    have h1 := (rlv_yloc v y1 hy1 _).2 hx
    have h2 := rlv_latS_mulLat v ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) _ _ (hge h1)
    rw [rlv_mulLat_inv, rlv_map_inv_mul] at h2
    exact (hY2 x).2 h2
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
