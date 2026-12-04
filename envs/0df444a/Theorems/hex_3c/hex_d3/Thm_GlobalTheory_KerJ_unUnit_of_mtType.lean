-- Prove2me | Theorems.hex_3c.hex_d3.Thm_GlobalTheory_KerJ_unUnit_of_mtType
-- name    : GlobalTheory.KerJ.unUnit_of_mtType
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:19:52.257132+00:00
-- url     : https://prove2.me/theorems/3cd3ee6c-678e-5cfd-87e1-df70faa7a82c
-- title:
--   Ker J: un Unit of mt Type
-- statement:
--   The Ker J construction uses the un Unit of mt Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntryUnramifiedUnit.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelEntryUnramifiedUnit.lean#L12-L17

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_a0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlaceStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderTypeStatement
import Definitions.hex_00.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryUnramifiedUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Host GlobalTheory.KerJ NumberField Classical
open GlobalTheory GlobalTheory.KerJ

theorem GlobalTheory.KerJ.unUnit_of_mtType : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ u μ, MtType u (t.O u μ).mt) → t.ent.UnUnit := by sorry
