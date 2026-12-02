-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncated_endpoint_norm_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:35.182515+00:00
-- url     : https://prove2.me/submissions/0acf4417-b6e3-426b-adbe-1a327cb68d38

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
public import Theorems.hex_1c.hex_b7.Thm_UnitaryProducts_Paper_hull_windowProj_eq_bandProj
public import Theorems.hex_b3.hex_82.Thm_UnitaryProducts_Prose_endpoint_projector_eq_directed_and_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let P := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2) A
    let Q := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2 + ‖A - D‖) D
    ‖P - Q‖ = ‖(1 - Q) * P‖ ∧
      ‖(1 - Q) * P‖ ≤ ‖A - D‖ / (bandGap hA hS - ‖A - D‖) := by
  intro a b P Q
  obtain ⟨hp, hq⟩ := hull_windowProj_eq_bandProj hA hD hS he
  change ‖UnitaryProducts.windowProj _ _ A - UnitaryProducts.windowProj _ _ D‖ = _ ∧ _
  dsimp [P, Q]
  rw [hp, hq]
  exact UnitaryProducts.Prose.endpoint_projector_eq_directed_and_le hA hD hS he
end UnitaryProducts.PaperProof
