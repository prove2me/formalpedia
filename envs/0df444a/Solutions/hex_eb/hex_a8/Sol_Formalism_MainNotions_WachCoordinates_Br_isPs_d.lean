-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.isPs_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:52.858523+00:00
-- url     : https://prove2.me/submissions/c4385467-62ea-4d66-953d-a26021f28197

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_54.hex_b6.Thm_Formalism_MainNotions_WachCoordinates_Br_isPs_one
import Theorems.hex_c5.hex_44.Thm_Formalism_MainNotions_WachCoordinates_Br_isPs_pS
import Theorems.hex_a4.hex_28.Thm_Formalism_MainNotions_WachCoordinates_Br_isPs_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_90.hex_e1.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {f : PowerSeries O} (hf : f ∈ PsM I.Bs) : IsPs W (I.d f) := by
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [I.d_p]
    exact isPs_pS s
  | one => rw [map_one]; exact isPs_one
  | mul x y _ _ hx hy => rw [map_mul]; exact isPs_mul hx hy
end Formalism.MainNotions.WachCoordinates.Br
