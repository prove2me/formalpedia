-- Prove2me | Theorems.hex_27.hex_4c.Thm_GlobalTheory_ColEvNorm_ev_ipAt_le_normAt_sq
-- name    : GlobalTheory.ColEvNorm.ev_ipAt_le_normAt_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:04:12.418511+00:00
-- url     : https://prove2.me/theorems/274c10fc-74be-5524-a360-8041769cc707
-- title:
--   Col Ev Norm: ev ip At le norm At sq
-- statement:
--   The Col Ev Norm construction uses the ev ip At le norm At sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramesTildeGammaValues.lean#L101-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramesTildeGammaValues.lean#L101-L126

import Mathlib
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_Divisibility_ColPins
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_80.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPartStatement
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesTildeGammaValues
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows GlobalTheory.ColRows
open scoped ComplexOrder

theorem GlobalTheory.ColEvNorm.ev_ipAt_le_normAt_sq : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) [IsTotallyComplex D.what₂.LL] (T : Formalism.L2.TiedDataSK ex) (P : RowSideFamily ex) (K : SquareIntegrableColumnsCompatible T P), ColPins K → K.c.mu P.A3.fam3.base3.μ0 = 1 → ∀ X0, IsFrames (P.A3.side3 P.Ps P.ψs P.Zs) X0 → ∀ v F, ((Formalism.L2.Col.mtildeGSD K.c.W K.c.Ch K.c.sel (K.c.mu P.A3.fam3.base3.μ0) K.c.Lv).ipAt (K.c.hP P.A3.fam3.base3.μ0) v ((K.c.ev P.Zs P.A3.fam3.base3.μ0 F).1).1 ((K.c.ev P.Zs P.A3.fam3.base3.μ0 F).1).1).re ≤ Formalism.HermitianLatticesTheory.normAt (Pi.basisFun D.what₂.LL (Fin ((P.A3.side3 P.Ps P.ψs P.Zs).nV P.A3.fam3.base3.μ0))) X0 v F ^ 2 := by sorry
