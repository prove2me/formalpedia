-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.Fu_leftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:35.160857+00:00
-- url     : https://prove2.me/submissions/15cf2dac-b479-467a-9cb7-7640ed863085

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_7a.hex_1a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_on
import Theorems.hex_5b.hex_a0.Thm_Formalism_MainNotions_BesselShellMomentBounds_Sset_sub_UH
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_05.hex_dc.Thm_Formalism_QuantumDeterminants_psiChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (hLS : LALeftS) (hσ : IsURepOn (UH (Hpk k r)) σ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (c : ℂ)
    {π : Mx k r → (Wp →L[ℂ] Wp)} (hπ : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {B : H → Wp}
    (hB : IsBesselMapSm z (psi k r z c) σ π B) (Φ : (Fin (r + 1) → ℝ) → ENNReal) {u : H}
    (hu : IsSmoothVec (k := k) (r := r) σ u) :
    ∀ s ∈ Sset k r z, ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) →
      Fu σ z B Φ u (fun i j => (s * Matrix.of x) i j) = Fu σ z B Φ u x := by
  intro s hs x hx
  have hsU : s ∈ UH (Hpk k r) := Formalism.MainNotions.BesselShellMomentBounds.Sset_sub_UH z hs
  have hsx : Matrix.of (fun i j => (s * Matrix.of x) i j) ∈ UH (Hpk k r) := UH_mul hsU hx
  rw [Fu_on z B Φ u _ hsx, Fu_on z B Φ u x hx]
  have e0 : (Matrix.of (fun i j => (s * Matrix.of x) i j) : Mx k r) = s * Matrix.of x := rfl
  rw [e0]
  have e1 : (fun a => lA k r z (s * Matrix.of x) a) = fun a => lA k r z (Matrix.of x) a :=
    funext fun a => hLS k r z hz s hs _ hx a
  rw [e1]
  obtain ⟨h, hh, m, hm, rfl⟩ := hs
  have e2 : σ (h * m * Matrix.of x) u = σ (h * m) (σ (Matrix.of x) u) := by
    rw [hσ.1.2 _ hsU _ hx]; rfl
  rw [e2, hB.2.2.1 h hh m hm _ (smooth_orbit hσ hu hx), norm_smul, (psiChar k r z c hz m hm).2, one_mul, hπ h hh]
end Formalism.MainNotions.LowestKTypeMultiplicity
