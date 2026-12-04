-- Prove2me | solution 1 for Formalism.IndefR.Seed.qDe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:47:45.798618+00:00
-- url     : https://prove2.me/submissions/f15853c7-a2e5-4a98-88ef-35ab4dac4a2a

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m)
namespace Formalism.IndefR.Seed
theorem _root_.solution (L : LevCh D T) (h : L.Is A3.A.μ0) : QDeAt L := h.Q_de
end Formalism.IndefR.Seed
