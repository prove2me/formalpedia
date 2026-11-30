-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_ylift_MemQ_768ef9a7fe5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:28:48.172699+00:00
-- url     : https://prove2.me/submissions/9e2201f1-e95a-410a-808f-117d77fdc239

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ
import Theorems.hex_9c.hex_33.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_hTCommQ
import Theorems.hex_2b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthAntiQ
import Theorems.hex_dd.hex_2b.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthOrthQ
import Theorems.hex_cc.hex_bb.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XspLeXplusQ
import Theorems.hex_2c.hex_01.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapOrthXQ
import Theorems.hex_95.hex_a9.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memThPairsQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r k : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hi : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    (hTh : Th'' Λ F F' F'' β = Hp Λ F F'') {y : S.V} (hy : y ∈ Ylift' Λ F F') :
    β y ∈ UUE Λ F F'' := by
  rw [← orthOrthQ (UUE Λ F F''), memOrthQ]
  intro h hh
  change h ∈ Hp Λ F F'' at hh
  rw [← hTh] at hh
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hh
  rw [memThPairsQ] at hp
  have hp1 : p.1 ∈ orth S (UUE Λ F F') := hp.1.1.1
  have hy1 : y ∈ UUE Λ F F' := hy.1
  have hy2 : y ∈ orth S (Xplus F') := hy.2
  have e1 : S.hT (β p.1) (β y) = 0 := by
    have e : S.hT (β p.1) (β y) = S.hT p.1 y := hi p.1 y
    rw [e]
    exact hTCommQ.mp ((memOrthQ.mp hp1) y hy1)
  have e2 : S.hT (β p.1 - p.2) (β y) = 0 :=
    memOrthQ.mp (mapOrthXQ hi hX (orthAntiQ (XspLeXplusQ F') hy2)) _ hp.2
  show S.hT p.2 (β y) = 0
  have e : p.2 = β p.1 - (β p.1 - p.2) := by abel
  rw [e, map_sub, LinearMap.sub_apply, e1, e2, sub_zero]
end PI.UnitaryGroupMassFormula.ScalEquivGen
