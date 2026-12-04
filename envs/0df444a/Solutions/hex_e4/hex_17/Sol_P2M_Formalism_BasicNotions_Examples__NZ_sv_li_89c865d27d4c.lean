-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:59.197676+00:00
-- url     : https://prove2.me/submissions/9b5a81cb-c9b1-4577-836f-29c6e12f25c4

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_cf.hex_6e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_single_li_fe187fefdf1c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
variable (hb : Function.Bijective eI)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : LinearIndependent (C.Ok (E.twI w) 1) (sv D C I E w j) :=
  (single_li (C.Ok (E.twI w) 1) (I.ix j) (IsFractionRing.injective _ _)).map' _ (vE D C I E w j).ker
end Formalism.BasicNotions.Examples₂.NZ
