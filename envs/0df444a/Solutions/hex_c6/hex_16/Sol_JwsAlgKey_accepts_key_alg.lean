-- Prove2me | solution 1 for JwsAlgKey.accepts_key_alg
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:39:55.906963+00:00
-- url     : https://prove2.me/submissions/b0da79cb-40f0-4716-b009-1326dc4dbaaa

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_accepts_key_alg {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) :
    ∃ k ∈ cfg.keys, k.kid = kid ∧ k.alg = alg ∧ op alg k := by
  exact h.2

end JwsAlgKey

open JwsAlgKey

theorem solution {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) :
    ∃ k ∈ cfg.keys, k.kid = kid ∧ k.alg = alg ∧ op alg k :=
  JwsAlgKey.aux_main_accepts_key_alg cfg op alg kid h
