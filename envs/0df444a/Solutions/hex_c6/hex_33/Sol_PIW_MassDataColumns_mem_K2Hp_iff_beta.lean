-- Prove2me | solution 1 for PIW.MassDataColumns.mem_K2Hp_iff_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:49.73632+00:00
-- url     : https://prove2.me/submissions/97a090a2-32d2-44b2-a9fe-7adb2e780ed0

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
import Theorems.hex_39.hex_33.Thm_PIW_MassDataColumns_cong_head
import Theorems.hex_e2.hex_06.Thm_PIW_MassDataColumns_mem_K2Hp_iff_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized)
    (u : D.what₂.Word) (p : TypX X) (x : KvH X u p.1) :
    x ∈ (unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1) ↔
      ∀ i : Fin D.R.k, MassDataIdxSteps.InModP X p X.B.g ((Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) ∪
        (fun j => PI.FinKW.vecV X.B.I p.1 (X.bw j)) '' {j | j.1 < i.1})
        (((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J ((xuP X hb u p)⁻¹ *
          ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) *
          xuP X hb u p) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) - 1) *ᵥ
          PI.FinKW.vecV X.B.I p.1 (X.bw i)) := by
  rw [mem_K2Hp_iff_cong X hb hK hL u p x]
  obtain ⟨h1, h2⟩ := cong_head X hb u p x
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨h1, h2, h⟩
end PIW.MassDataColumns
