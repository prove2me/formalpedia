-- Prove2me | solution 1 for Formalism.L2.Host.HostTied.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:17.19664+00:00
-- url     : https://prove2.me/submissions/763c7918-90e2-4910-93a8-87cce26e3a61

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.HostTied
variable {D : D7} (T : HostTied D)
namespace Formalism.L2.Host.HostTied
theorem _root_.solution (D : D7) : Nonempty (HostTied D) := by
  let jLL : D.what₂.LL →ₐ[ℚ] Qb := IsAlgClosed.lift
  let _ : Algebra D.what₂.LL Qb := jLL.toRingHom.toAlgebra
  let _ : Algebra D.what₂.LL ℂ := D.what₂.embLL.toAlgebra
  have : Algebra.IsAlgebraic D.what₂.LL Qb := by
    have : IsScalarTower ℚ D.what₂.LL Qb := IsScalarTower.of_algebraMap_eq fun x => (jLL.commutes x).symm
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) D.what₂.LL
  let ι : Qb →ₐ[D.what₂.LL] ℂ := IsAlgClosed.lift
  let j : D.host.E →ₐ[ℚ] Qb := (jLL.toRingHom.comp D.embE).toRatAlgHom
  refine ⟨⟨⟨j, ι.toRingHom, fun x => ?_⟩, jLL.toRingHom, fun y => ι.commutes y⟩⟩
  show ι (jLL (D.embE x)) = _
  rw [← D.embE_φ₀]
  exact ι.commutes (D.embE x)
end Formalism.L2.Host.HostTied
