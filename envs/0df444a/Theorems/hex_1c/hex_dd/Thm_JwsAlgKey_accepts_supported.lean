-- Prove2me | Theorems.hex_1c.hex_dd.Thm_JwsAlgKey_accepts_supported
-- name    : JwsAlgKey.accepts_supported
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:33:52.588416+00:00
-- url     : https://prove2.me/theorems/1cddcdf5-1d7b-5b9c-896b-049bd4cf9a1b
-- title:
--   An accepted token uses a supported algorithm
-- statement:
--   For every configuration, check, algorithm label $a$ and identifier $i$: if the token naming $a$ and $i$ is accepted, then $a$ is in the configuration's supported list. So the verifier uses no algorithm outside the list the caller specified. Source: RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1) (MUST NOT use any other algorithms).
-- source:
--   RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1)

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- An accepted token uses a supported algorithm. -/
theorem accepts_supported {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) : alg ∈ cfg.supported := by sorry

end JwsAlgKey
