-- Prove2me | Theorems.hex_46.hex_a1.Thm_P2M_GlobalTheory_TopAgree_frGL_mul__eb47b41a8f16
-- name    : P2M_GlobalTheory_TopAgree_frGL_mul__eb47b41a8f16
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:57.992455+00:00
-- url     : https://prove2.me/theorems/46a1010c-bd07-595e-a085-13c7585d9f35
-- title:
--   P2 M Global Theory Top Agree fr GL mul  eb47b41a8f16: P2 M Global Theory Top Agree fr GL mul  eb47b41a8f16
-- statement:
--   The P2 M Global Theory Top Agree fr GL mul  eb47b41a8f16 construction uses the P2 M Global Theory Top Agree fr GL mul  eb47b41a8f16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTwistChainIdentity.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTwistChainIdentity.lean#L18-L20

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevSph
import Definitions.hex_64.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLocHom
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_88.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistChainIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopVol GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.TopAgree
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_TopAgree_frGL_mul__eb47b41a8f16 {n : ℕ} (β : GL (Fin n) (Formalism.IndefR.Lev.EAf D)) (y : GL (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E)) :
    Formalism.L2.DIV.frGL β y * β = β * Formalism.L2.DIV.intGL D.host.F D.host.E n y := by sorry

alias «GlobalTheory».«TopAgree».«frGL_mul'» := P2M_GlobalTheory_TopAgree_frGL_mul__eb47b41a8f16
